# JRB Star 3 — Treasure of the Ocean Cave (0xA, `VERSION_JP`)

Machine-checked CompCert 3.15 + Rocq 8.19.2 + Flocq verification targeting **Jolly Roger Bay
Star 3 ("Treasure of the Ocean Cave")** in `VERSION_JP` (`F3D_OLD`) with **0 A-presses / 0 A-holds**.

## Top-level frozen specification & honest residual scoreboard

- **Frozen target specification:** [`proofs/Linked/JRBTopSpec.v`](proofs/Linked/JRBTopSpec.v)
  (`JRB_STAR3_0xA_SPEC`) — states directly over CompCert `ClightBigstep.eval_funcall` on the 70-TU
  linked JP program (`JRBLinkFull.jrb_linked_full_70`) that starting from `Genv.init_mem` with a
  512-byte EEPROM whose JRB Star 3 bit is `0`, for any `n` frames of hardware `A = 0` controller
  inputs (`buttonDown & 0x8000 = 0`, `buttonPressed & 0x8000 = 0`), the JRB Star 3 bit in both
  `gSaveBuffer` and EEPROM remains `0`.
- **Top-level assembly theorem:** `jrb_star3_0xA_never_marked_done_residual` in
  [`proofs/Linked/JRBTopAssembly.v`](proofs/Linked/JRBTopAssembly.v) (**0 `Admitted`**, **0 custom
  axioms** — `Print Assumptions` contains only standard Coq classical/PI/FE + CompCert `Events.*`).

### Discharged spine links (4/10)
1. `Remaining_1_InitMem_70TU_Invariants` (`OpTopInit70.v`) — `Genv.init_mem` boot invariants.
2. `Remaining_2_SaveFile40_OnFull70_And_EraseCopy` (`OpSaveFile40OnFull70.v`) — all 40 `save_file_*`
   functions + erase/copy preservation.
3. `Remaining_3_Full70_CallGraph_And_Eeprom_SaveCollapse` (`OpTopSaveCollapse70C.v`) — 70-TU
   call-graph / EEPROM save-collapse bridge.
4. `Remaining_4_UpdateMarioInputs_Hardware0xA_And_Hazards` (`OpTopMarioGeoInputs{A..L}.v`) —
   `update_mario_inputs` hardware `A = 0` & hazard-flag discharge.

### Explicit residual hypotheses on `jrb_star3_0xA_never_marked_done_residual` (6 open)
All compiled staging proofs progressing toward these 6 residuals (0 `Admitted` each) live under
[`proofs/Linked/Unwired/`](proofs/Linked/Unwired/) and are compiled by `make` without violating
the `unused ⇒ unwired` firewall:
5. `Residual_5_ExecuteMarioAction_Raw_0xA_Closure` — staging in `Unwired/OpTopActionClosure70{A..F}.v`
   (full `mario_process_interactions` loop + `check_kick_or_punch_wall` closed).
6. `Residual_6_ExecuteMarioAction_To_ClightRegionStep` — staging in `Unwired/OpCoreSurfColl*.v`,
   `Unwired/OpCoreHelpers*.v` (8/8 speed updaters closed), `Unwired/OpCoreMarioStep*.v` (5/6
   collision/step closed: `find_floor`, `find_ceil`, `find_wall_collisions`, `perform_ground_step`,
   `perform_water_step`).
7. `Residual_7_JRBA1_SurfacePartition_And_DynamicObjects` — staging in
   `Unwired/OpTopUpdObjFull70{D..N}.v` (`detect_object_collisions`, `unload_deactivated_objects`,
   `unload_object` closed).
8. `Residual_8_JRBA1_Star3_Collision_And_UpdateObjects_Step` — staging in
   `Unwired/OpTopUpdObjWire8.v` and `Unwired/OpTopUpdObjSaveSafe8{,B..G}.v` (all 13/13 remaining
   non-`interact_star_or_key` reachable callers + 7/9 pruned callers runtime-excluded).
9. `Residual_9_LvlInitOrUpdate_Step` — staging in `Unwired/OpTopLvlInitFull70{B..N}.v`
   (`initiate_painting_warp`, `initiate_delayed_warp`, `play_mode_normal`, `init_level`,
   `save_file_reload`, `set_background_music`, and top-level `lvl_init_or_update` dispatch closed).
10. `Residual_10_LevelScriptExecute_Step` — staging in `Unwired/OpTopScriptFull70{A..M}.v` (9/9
    callbacks, `cmd_exit`, `render_game` 10/11 callees, 94/94 zero-indirect callees, 28/28 RO
    jump-table handlers + `0x1D` closed).

Shared reflection & stepping engines also live in `Unwired/` (`OpFull70ReflectFrame.v`,
`OpClightStepTactics.v`, `OpClightForward.v`).

## Build & verify

From the repository root (with `vendor/sm64` initialized and `source pipeline/env.sh`):

```sh
make -C jrb generated-all        # lift VERSION_JP Clight ASTs into jrb/generated/ (gitignored)
make -C jrb proofs               # build all wired + Unwired JRB proofs
python3 pipeline/check_unwired.py jrb/proofs
bash jrb/pipeline/audit_assumptions.sh --wired-only
```

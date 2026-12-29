# Mario's own turn: what is left of `TurnRow.turn_nt` at `bhvMario`

The row: from the walk's invariant at his stage (`NonTerWalk.FS Sn0`), one real `cur_obj_update` of his
slot k0 gives `An m'` (MWF, no-A, Phi, plat, `obj_w`), and k0 is still in ring 0.
False on real states: none found. Phantom: `obj_w` lets his oBehavior be a box's or a cannon's while he runs
`bhvMario` (no clause ties it), so `act_ok` asks a bound of his own oAction @332. Real: it is always `bhvMario`.

## The stages of the turn

| Stage | What runs | Footprint already proved | `obj_w` step |
|---|---|---|---|
| 1 script | `bhvMario`'s words up to the native call | `MarioEnd.ENTRY` (`fr (EN k0)`: k0's script words, delay, oFlags, hitbox) | own cells only; `EmaCall.gh_call` gives MWF / Phi / no-A at the call |
| 2 action | `execute_mario_action` | `MarioFoot.MFw` (`FrameRun.frame_FS` gives MWF, Phi) | table below; `Unwired/MarioOwn.v` |
| 3 copy | `copy_mario_state_to_object` | `MarioCopy.copy_fr` (k0's raw words only) | every group (a) clause again, same lemmas |
| 4 sparks | particle spawns, evictions if the pool is full | `MarioRel.LS`: `OtherKeep.Hk`, `ListRel.LSR` | not a "kept" step: rings and free list change. Use `SpawnPc.spawn_pobjc` / `evict_pobjc` per spawn |
| 5 tail | timers, distance, freed local | `SlotMore.tail_cells` | own cells only |

`Hk` and `LSR` name only the tracked rings (0, 4, 9; 6 for scripts), so they cannot give stage 4's `obj_w`.

## The clauses at stage 2, start of the turn to the action's end

(a) Kept, no store there (PROVED: `Unwired/MarioOwn.own_ema`). Footprint: `EmaEmb.c_g` (globals), `c_o` (other slots, all but
oInteractStatus @308), `c_h` + `MFw.mf_num / mf_coll / mf_his` (his cells).

| Clauses | Note |
|---|---|
| gol rings free part free_off mario script red dry12 cmdtab coll ctr scr resp gfx par ncoll mcoll bhv pca fix | whole clause |
| debug (sDebugPage half), ter (all but the two meshes), coin2 (rc_tie, hsl_ok) | the named part |
| vm act cls pin flg n24 tie (oBehavior half) | every slot but k0 |

(b) Already concluded, or follows from proved facts, with no new store fact
| Clause | From |
|---|---|
| vm, tie (oBehavior half) at k0; mvm, mact | the script machine: `MarioEnd.mario_turn` (HV'), `MarioEnd.VMK` |
| flg at k0 | `MarioEnd.EMB.eb_f` (`bstill`: oFlags clear of the moving bits); compare its mask with `msk MARIOS` |
| surf_obj | `EmaSurf.so_mf` (the lists) + angles: a listed surface's object is in ring 9 (`HoldFrame.S1`, `EMB.eb_s1`), so not k0 |
| cls (surface half) | `EmaSurf.surf_end` gives the list walk; same argument |
| msurf (m->floor) | `PoolData.floor_slot` inside `ffw`, from Phi at m' |
| coin2 (coin #2 itself) | only a touched slot gets @308 written (`mf_ist`): not collided (`ow_mc2`), and not a cannon (pin: type decides the script) |
| coin2 (rcount) | a marked red coin is active (`ListRel.red_live`, held at Sn0), so `rc_done` is false before and after |

(c) Needs a value fact
| Clause | Store and value |
|---|---|
| stale | MarioState @120 interactObj, @124 heldObj, @128 usedObj, @132 riddenObj: null or a pool slot. @124 and @132 are unchanged on the walk (`FfKeepCheck.fk_same`), not exported by `MFw`. @120 and @128 are stored from the collided list (`ow_mcoll`: slots) |
| tie (usedObj half) | entering a pole / cannon action stores usedObj: the collided pole or cannon, listed and running its script (`ow_pin`, `ow_cls`, `ow_pca`) |

(d) The frame record says nothing
| Clause | Missing |
|---|---|
| cls pin mc2 at k0 | his own oInteractType @304 |
| n24, act at k0 | his own node type @0; oAction @332 (or a clause: his oBehavior is `bhvMario`) |
| order spool anim dp, ter (meshes), debug (gDebugInfoFlags) | globals of `PollKeep.ow_ids` not in `MarioFoot.mf_ids` (`MarioOwn.ow_miss`) |

## State of the proof (all in `Unwired/`)

- The walk's new fields are in: `MarioFoot.mf_ist / mf_st / mf_use` and the longer `own_cells`. They close (c) and (d).
- `MarioRest.rest_ow`: `ow_core` after, from `ow_core` before and the frame facts, on two memories.
- `MarioSurf`: the surface lists, `m->floor`, his slot-table row. `MarioOwn.ema_ow`: the clauses together.
- `MarioCopyOw.ema_x` (stage 2) and `turn_x` (stages 2 and 3), at the real calls.

False on real states, so stated on a ghost: in the first frame of his script `obj_w` does not hold at the memory
`execute_mario_action` leaves. His command pointer (@460) still names word 0 (only `cur_obj_update` writes it, after the loop) but
`BEGIN_LOOP` has pushed the stack, and no reachable state has both (`MarioOwn.his_start`). The ghost `x` is the real memory
but for his script's cells @460 .. @501, which it has from `EmaCall.GH`'s ghost (`MarioSplice.splice`).

- `MarioPhi.tr_pobjc`: all of `Pobjc` after a change of his own slot, from a source with no `obj_w` (his slot number is enough).
- `MarioGhost.turn_ghost`: after the copy there is a ghost `x` with `Pobjc x`, the real nextblock, `Mem.unchanged_on Pfr x m3` and `nvB scr x m3`.
  These are `SpawnRow.took_ghost`'s first four premises.

The ghost takes only the live script words (`MarioOwn.LVC`: @460, @464, the pushed words) from `g`. `g`'s bytes above its stack may hold any old
pointer, so a ghost with all 42 bytes is not known to be closed.

`turn_ghost` also hands on the state the ghost's script cells hold. Its premises: `RVK` is `MarioCall.rvk_call`, from the script machine's state at the
call (`MarioCouV.mario_couv`'s `HupdV`).

Stage 4 does not use `took_ghost` directly. `NativeSpawn.JS` (the machine's state, and a ghost with `Pobjc`) is kept by a whole `spawn_particle`:
`MarioSpawn.part_js`, his own store @224 included. `MarioUpd.upd_p` is `bhv_mario_update` with the value of `particleFlags` kept, and `row_p` says which row
spawned. `MarioLoopJ.upd_js` puts the stages together: JS after the update, from `MarioEnd.CALL` and the state at the call.

OPEN fact about the game, `MarioLoopJ.PFB`: `execute_mario_action`'s result is a number with none of the bits 32, 256, 4096 (bubbles, shallow water wave and
splash: `ObjWorld.water_cut`, whose children `obj_w` does not hold for). It needs a walk of his action code that carries the word (bm, 8).
`ParticleBits` has the census for two other bits (64, 512) only. Bits 256 and 4096 are set when `terrainSoundAddend` says water, so the walk
must also carry that word, from `waterLevel` far below his floor; bit 32 is set by code for submerged actions. That is from reading the C, not checked.

Stage 5, all parts exist. `QB` for `mario_couv`: `MarioEnd.QB` and JS without the machine's state (cursor, ghost). It must also hold at the start of the
script loop: `EmaCall.gh_pre` for the ghost, `PreKeep.h_sfr` for `nr9`. After the loop `mario_couv` gives `Vo m3 st'` and `ext st'`; then
`ObjRows.inv_fin` (JS to `INVk`), `PostKeep.post_keep_flg`, `ObjInv.inv_free`, `ObjExit.inv_exit`, as in `ObjStep` after its `cou_real`. `QA` and its steps
are those of `MarioEnd.mario_turn`. The ring half of `turn_nt` comes from the lists of `MarioEnd.QB`.

Trap: with `In st vm_tab` in the context, `eassumption` / `eauto` unfold the table and hang; as a Section hypothesis it hangs at once (use `exists s, s = st /\ In s vm_tab`).

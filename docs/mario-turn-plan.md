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

`turn_ghost` asks two things that the wiring must give (both true of the real game, neither proved yet):

1. `MarioCopyOw.RVK`: at the call the real live script words are numbers or script pointers. The script machine knows it (`V m st` at CALL_NATIVE, and
   @460 is untouched since the frame's start), but `MarioCou.Hupd` hands on only `QA m`. Give `Hupd` that state too (MarioCou, MarioEnd).
2. The temp `_particleFlags` is a number (a pointer would pass the i32 cast into raw word 27). It is `execute_mario_action`'s result,
   a load of `m->particleFlags` @8 or the constant 0.

Next, stage 4: one `spawn_particle` run on the real memory gives the rest of `took_ghost`'s premises:

- `Hcur`: `gCurBhvCommand` holds a script pointer. It comes from the same machine state as 1, and no particle spawn writes the cursor.
- the value side (`SpawnNv.NI` for every closed set): `SpawnNv.s2_soao` / `s2_ocpa` cover the callees; `spawn_particle` itself needs an `nv_chk`.
- `FullPool.took`, the rings, `SpawnOw.spawned`, `gfx_ok`, zero angular velocity: `SpawnRow.row_k` does this for SPAWN_CHILD; use it as the model.

`ghost_out` is the next ghost. Before the spawn `spawn_particle` ORs a bit into the parent's raw word 22 (@224), which is not in `took_ghost`'s
footprint: carry the ghost over that own store first. `FieldWin.UWIN` holds 208..232, so neither `obj_w` nor PhiW reads it.
After the loop comes stage 5, where the script machine gives the real cells one state again and the
ghost goes away.

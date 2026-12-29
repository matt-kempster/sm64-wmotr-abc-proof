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

OPEN fact about the game, `MarioLoopJ.PFB` (the plan for it: `PfDry`'s header): `execute_mario_action`'s result is a number with none of the bits 32, 256, 4096 (bubbles, shallow water wave and
splash: `ObjWorld.water_cut`, whose children `obj_w` does not hold for). It needs a walk of his action code that carries the word (bm, 8).
`ParticleBits` has the census for two other bits (64, 512) only. Bits 256 and 4096 are set when `terrainSoundAddend` says water, so the walk
must also carry that word, from `waterLevel` far below his floor; bit 32 is set by code for submerged actions. That is from reading the C, not checked.

Stage 5: `MarioTail.JW` is JS without the machine's state. The script engine keeps it (`jw_pfr`), it holds after the prologue (`jw_pre`), and after the tail
the real memory itself has `Pobjc` (`jw_tail`: the ghost is gone). The update's freed local is not `ObjInv.inv_free`'s case: after his action the ghost is as
new as the real memory, so the local is one of the ghost's blocks. It is private instead (`MarioCouV.cou_priv`), so the free changes nothing (`pobj_free`).

The whole turn: `MarioTurnW.mario_turn_nt` (`TurnRow.turn_nt` at `bhvMario`), and `turns_nt_of`: `TurnRow.turns_nt` from `mario_dry` (PFB, at the
symbols) and `turns_other` (the other scripts' turns). Its other hypotheses are all in `HeightFrame` where `Hobj_turns` is used (`Hls`, `Hdma_floor`,
`Hdma_anim`, `Hsqrtf`, `Hsqrtf_float`, `Hsqrtf_val`, `HSafeB_syms`).

## Wiring

1. Leave `Unwired/`, with nothing else: MarioSplice, MarioPhi, MarioSurf, MarioRest, MarioOwn, MarioCopyOw, MarioGhost, MarioCouV, MarioSpawn, MarioUpd,
   MarioCall, MarioLoopJ, MarioTail, MarioTurnW. None imports `HeightFrame`. PfDry and BitSat stay until they prove `mario_dry`.
2. First move the statements `WAT`, `PFB`, `mario_dry` and `turns_other` to a small file (`MarioDryRow`) that needs `MarioEnd` and `TurnRow` only: a reader of the row, PfDry
   and the capstone's statement then do not load the proofs. Loading MarioTurnW takes over 20 GB in the language server: measure `HeightFrame` with it before landing.
3. The row, in `HeightFrame` and in `NoAImpliesNoFlyFrame` (which passes it on): the second half of `Hobj_turns`, `mario_hole -> turns_nt`, becomes
   `mario_hole -> mario_dry /\ turns_other`. `objects_linked12` gets `turns_nt` from `turns_nt_of`. `turns_ter` does not change.
4. `TurnTab.turn_scripts` keeps `bhvMario`: it is also the list of scripts for which the native rows ask nothing. So `TurnRow.turn_counts` does not change.
5. `mario_turn_real` stays: it gives the lid rule's `H5`, which this row does not say. `MarioCou.mario_cou` is a special case of `mario_couv` and
   `MarioEnd.mario_turn` repeats `turn_syms`' script steps: one proof could give both, but MarioEnd is under EmaRow, so only after landing.
6. TRUST: `Hobj_turns` is six scripts' whole updates (the table row, the text of 0.7, line "Mario's update leaves coin #2 alone"): Mario is no longer among them.
   New row text: "no particle bit of water": when his action code returns in his own update without an A press, the bits 32, 256 and 4096 (bubbles, shallow
   water wave, water splash) of the result are clear. Why believed: WMotR has no water box, `PfDry`'s census of who sets them. It is not proved.
7. SKILL "Open surface": Mario's turn is replaced by `mario_dry`; next step is PfDry's header.

Trap: with `In st vm_tab` in the context, `eassumption` / `eauto` unfold the table and hang; as a Section hypothesis it hangs at once (use `exists s, s = st /\ In s vm_tab`).

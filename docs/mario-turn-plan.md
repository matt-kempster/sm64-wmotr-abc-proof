# Mario's own turn: what is left

`TurnRow.turn_nt` at `bhvMario` is proved (`MarioTurnW.mario_turn_nt`) from one open fact, `MarioDryRow.mario_dry`; `HeightFrame.Hobj_turns` assumes that fact
and the other scripts' turns (theorems now: `MarioDryRow.done_turns`).

## Open: `mario_dry` (`PFB`)

`execute_mario_action`'s result, at a call in his own update (`MarioEnd.CALL`), is a number with none of the bits 32, 64, 256, 4096 (bubbles, water splash, shallow
water wave and splash: `obj_w` does not hold for the children of three, `ObjWorld.water_cut`, and pins the height of `bhvWaterSplash`, `sink_at`). It needs a walk of his action code that carries the word particleFlags (bm, 8), and
terrainSoundAddend (bm, 20), because bits 256 and 4096 are set when that word says water. The plan, and what is proved of it: `Unwired/PfDry.v`'s header
(`BitSat.v` is its first piece). Bit 64 is set only by the handlers of two actions outside `R_noA` (`ParticleBits.plunge_acts`). It changes the walks and a `MarioFoot` field, about 16 CPU-hours of rebuilds.

## Facts to know before touching the proof

- Stages, as the files name them: 1 his script up to the native call, 2 `execute_mario_action`, 3 the copy to his object, 4 the particle spawns, 5 the tail.
  Groups of `obj_w`'s clauses at stage 2: a, no store there; b, from facts already proved; c, by a stored value; d, his own cells and the globals.
- In the first frame of his script `obj_w` is false at the memory `execute_mario_action` leaves: his command pointer (@460) still names word 0, but `BEGIN_LOOP`
  has pushed the stack (`MarioOwn.his_start`). So the clauses are carried by a ghost memory, the real one but for his script's cells (`MarioSplice.splice`,
  `MarioGhost.turn_ghost`), until the tail (`MarioTail.jw_tail`), where the real memory has `Pobjc` again.
- A new clause in `obj_w` must be kept by `MarioOwn.own_ema` / `MarioRest.rest_ow` (the action), `MarioCopyOw` (the copy), `MarioPhi.tr_pobjc` and
  `MarioTail.jw_tail` (his own cells). Particle spawns use the shared `NativeSpawn` lemmas.
- `EmaRow.mario_turn_real` stays: it gives the lid rule's `H5`, which this row does not say. `MarioCou.mario_cou` is a special case of `mario_couv` and
  `MarioEnd.mario_turn` repeats `MarioTurnW.turn_syms`' script steps: one proof could give both.
- Trap: with `In st vm_tab` in the context, `eassumption` / `eauto` unfold the table and hang; as a Section hypothesis it hangs at once
  (use `exists s, s = st /\ In s vm_tab`).

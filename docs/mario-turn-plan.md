# Mario's own turn

`TurnRow.turn_nt` at `bhvMario` is proved (`MarioTurnW.mario_turn_nt`) with `DryRow.mario_dry_ok`: `execute_mario_action`'s result has none of the bits 32, 64, 256, 4096 (header of `PfDry.v`).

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

# A one-update positive speed on the finish-room wall

**+373.625091552734375 is reachable on this 0-A stage replay.** The dive reflects on wall 698 and sets backward air knockback. Mario's forward speed becomes −16 on the next update. The positive peak exceeds +360.845, but this route provides no sustained uphill launch at that speed.

Kieran made the lower-rail speed buildup and the T11 recording. nim identified T11. This test uses Kieran's first 1,987 inputs and then replaces the return. It starts from the normal slide warp, with A released throughout the movie. The JP verifier stages the castle window approach before PSS and starts matching movie inputs at zero-based index 34. The US replay starts from the movie's paired castle state.

| Completed samples | Buttons and raw stick | Signed speed at last sample | Result |
| --- | --- | ---: | --- |
| 1986 | Original through input 1985 | −399.996674 | Freefall landing on floor 1131 |
| 1987 | Original input 1986 | −401.375183 | Freefall against wall 767 |
| 1988–2001 | No buttons, (0, −100) | −389.475098 | Airborne, heading toward +Z |
| 2002 | B, (0, −100) | +373.625092 | Wall 698, position (−6972.01123, −4346.23779, 4168), yaw −32768 |
| 2003–2007 | No buttons, (0, −100) | −14.400000 | Already −16 at 2003 |

The [dive initializer](../../../../../reference-sm64-decomp/src/game/mario.c#L856) adds 15 to the negative speed. The [dive](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L777) applies air control and a [wall reflection](../../../../../reference-sm64-decomp/src/game/mario_step.c#L89). At sample 2002 the resulting velocity is (0, −60, −373.625092). The [knockback handler](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L1156) requests −16 on the following update.

## Local searches

The JP replay branches twice. Each branch restores the indicated controller-reached state before every trial and varies the next raw stick over all 65,536 signed byte pairs. The buttons are fixed.

- After 1986 with no buttons, 30,357 sticks give freefall. The most negative speed **among those freefalls** is −401.37518310546875. Kieran's original stick (−9, −121) achieves it.
- Across **all** 65,536 stick outcomes, the lowest signed speed is −401.3779296875. Stick (−7, −128) gives that value in a stomach slide. The measured velocity is only (0.13806, 0, −89.99989). The next stick (0, −100) gives +85.075615. This extra magnitude in the signed field is unavailable for the wall launch.
- After 2001 with B, all 65,536 sticks give backward air knockback. The greatest signed speed is +373.625091552734375. The stick (0, −100) achieves it.

The searches cover a single next input each. Earlier inputs, different buttons and other charging spots remain open.

## Reproduction

Run [verify.py](verify.py) with the project's Wafel JP Python. Pass a local copy of the movie with Kieran's opening as the positional argument. The script checks its prefix hash. Add `--all-sticks` to repeat both searches. A normal run checks the two peaks and next-update speed.

To compare stock US, use the [stock observer](../../hsg/observe-hsg.lua) with the [US replay setup](../../hsg/README.md#reproduce-the-original-movie-measurements). In a local copy keep inputs 0 through 1986 inclusive and append exactly the final 20 inputs above. Set the movie length to 2,007 inputs and use the original paired castle state. Pass the complete CSV to the verifier as `--stock PATH`. The US observation and the JP replay agreed on action, position, velocity and signed speed at all 1,973 samples from 35 through 2007. The check compares the logged decimal values as binary32 numbers. Mupen timed out on exit after recording the full trace. The alternative stomach slide and both sweeps are JP measurements.

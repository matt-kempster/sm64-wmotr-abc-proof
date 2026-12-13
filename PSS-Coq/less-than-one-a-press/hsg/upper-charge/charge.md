# How fast can the floor 1541 cycle get?

**The prepared upper-rail cycle reached −200.991806 in Wafel JP.** Every unbuttoned next stick that landed back on the narrow edge reduced its magnitude below 200. The [eight-reflection approach](../pre-1186/geometry.md) uses **+360.845** at (2225, −1936.9182, −2729.6057), yaw −19498, in first-person deceleration. The charge still needs another way to gain roughly 160 units of magnitude, change direction and action, and get to that position.

## Controller test

I reused the [prepared −100 landing](../replay-alternate-seams.py) at (2275.75, −1826.068359375, −1618), facing yaw 0 and traveling toward −Z. The landing is supplied. The first 1,606 updates use [trial 1541](../alternate-seam-inputs.csv). Replacing the next three sticks with (−30, −95), (18, −119), (−8, −120) takes the peak from −200.974548 to −200.991806. No buttons are held during charging. The verifier checks every odd update for freefall over the death plane and every even update for a landing on floor 1541. At update 1,609 Mario is at (2276.012451, −1826.068359, −1618), facing yaw 0.

I tested all 65,536 signed byte pairs for the next stick with all buttons released from each of those two freefall states. An edge return means landing on floor 1541 at Z = −1618 and 2275 ≤ X < 2276.

| Starting freefall | Edge returns | Fastest edge return | Landings at X = 2225 | Still airborne |
| --- | ---: | --- | ---: | ---: |
| Prior | 6,862 | −199.996506 with (13, −67) | 5,475 | 53,199 |
| Revised | 6,813 | −199.995789 with (20, −66) | 5,725 | 52,998 |

The revised run can land at −200.141800 with (−7, −128), but that puts Mario at X = 2225. He has lost the edge by 50 units. The airborne cases include states that moved off the rail. The sweep covers one update from two states. Other button choices, later returns and other charging cycles remain open.

## Why the speed stalls

[The front triangle at line 1667](../../../../../reference-sm64-decomp/levels/pss/areas/1/collision.inc.c#L1667) is at Z = −1668, 50 units from Mario. The perpendicular side at X = 2275 extends from Z = −1668 to −1719 (lines 1661–1662). A [ground quarter-step](../../../../../reference-sm64-decomp/src/game/mario_step.c#L329) moves by floor normal Y times velocity divided by four. An [air quarter-step](../../../../../reference-sm64-decomp/src/game/mario_step.c#L621) omits the floor factor. The 50-unit threshold in the −Z component is therefore 200 / 0.995059371 ≈ **200.993032** on the ground and **200** in the air.

At update 1,609 the revised ground step first tested Z = −1667.999634. It caught the front and returned to Z = −1618. As a diagnostic I changed only the speed magnitude and corresponding horizontal velocities of the prior landing at update 1,608, preserving direction and stick. At a supplied −200.01 the same front push worked. At −200.1 the first probe reached Z = −1668.021484 and contacted the side instead. Mario ended the update in a stomach slide at X = 2225.078125. A supplied −360 also hit the side and stayed in a stomach slide.

This gives a simple conditional estimate. For a ground quarter-step that stays between X = 2275 and 2277 before any push, travels toward −Z by at most 50 and uses the ordinary [sliding velocity](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L196), the maximum horizontal magnitude is about 4 × √(2² + 50²) / 0.995059371 ≈ 201.154. At 360.845, keeping the same 50-unit depth would require at least 74.55 units of sideways travel in one quarter-step. That rules out building to the launch speed by simply continuing this narrow pattern. A different wall interaction or a different rail would need a separate test.

## Replaying the check

Use the workspace Wafel Python environment with [charge-replay.py](charge-replay.py) and the local movie variant `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64` as the positional argument. The verifier checks its input prefix and uses Kieran’s samples 34 through 809 to prepare the landing action. The default run compares the two endings and three diagnostic probes against [charge-jp.csv](charge-jp.csv). Add `--all-sticks` to repeat both full next-stick sweeps. The original movie and state are excluded from this report. nim identified T11. Kieran made the supplied reference recordings.

# How much of the wall 768 adjustment survives charging?

The [slow slide along 768](wall-climb-map.md) has about 95 units of room. The ordinary charge returns to **one unit of that strip**. On the last movement of a charge as fast as the recorded −401.120728, Mario can get at most **0.246 units** past the edge under the conditions below. A different entrance could change the timing or the controls available later. Carrying tens of units of X offset straight through this loop is ruled out.

## Why the rail pulls the positions together

Wall 768 has normal (0, 0, −1) and offset −1778. Its isolated radius-50 push leaves Z at −1828 and does nothing to X. At this Z the [static calculator](../instrumentation/fast-reset/charge_strip.js) finds 96 integer X columns on triangle 982, from −5837 to −5742. The game's `find_floor` truncates X toward zero. The easternmost column therefore includes **−5743 < X ≤ −5742**. Its height is −3925.2431640625. Each column farther west is lower than its neighbor by 4, 5 or 6 multiples of 1/4096.

Start with a takeoff at this top height, like [sample 916](../instrumentation/east-charge/observations.csv). Assume the usual slide off the east edge, fixed Z at the floor queries, no other horizontal corrections, no canceled steps, and an ordinary landing back on 982. The ground slide sets vertical velocity to zero. On the first air update, gravity acts **after** the four quarter-steps. A landing during this update requires the floor to be at least as high as Mario. Only the top column qualifies. Eastward motion on the next ground update keeps him in that column until the quarter that crosses the edge. The drop keeps the previous Y. The argument repeats for any number of these cycles. More generally a first-update landing cannot move to a lower column than the last support.

## What changes if we keep a little less speed?

These are upper bounds with independent slack in several quantities. They do not guarantee an input achieving an endpoint. Speed means the magnitude of the negative forward speed on the release. The displacement counts only the final crossing beyond X −5742, before any new freefall input.

| Minimum release speed | Maximum eastward speed | Maximum distance past the edge | Largest slide yaw toward +X from +Z |
| ---: | ---: | ---: | ---: |
| 400 | 15.184545 | 3.771973 | 397 |
| 400.5 | 11.308211 | 2.809083 | 295 |
| 401 | 5.079340 | 1.261719 | 132 |
| 401.1 | 2.299071 | 0.571290 | 61 |
| 401.120727 | 0.989137 | 0.245606 | 31 |

Use the [westward return conditions](../instrumentation/oblique-limit/README.md), including incoming X velocity between −28 and 0, the ordinary front-plane air test, the specified steering and friction bounds, old and rotated speeds at least 300 and positive outgoing X. Require that the resulting horizontal velocity is used without modification, with positive Z for the yaw column. The table is a calculator consequence of existing [Rocq inequalities](../proofs/Oblique982.v). It adds no new Rocq theorem.

* Write `t` for steering sine and `r` for release speed. The intermediate bound `J` in `Oblique982.combine_bounds` and the squared speed error give `r² ≤ (401.125 − 3.5 t²)² + 0.25`. The calculator checks rational cutoffs for |t| in thousandths. At the record magnitude |t| must be below 0.037.
* In the positive-X direction, the rotation is largest if incoming X is zero, input strength is full and incoming Z is the plane maximum 400 + 1/4096. For an upper bound use the sine cutoff rounded up. Multiply the rotated X by at most 401 and divide by at least 300 in the game's order. The slope adds a nonpositive X term and the loss factor cannot increase positive X. The last ground quarter starts at X ≤ −5742 and adds the floor normal Y times X velocity divided by four. Round each step to binary32.
* The squared speed error and X speed below 16 give Z speed above 399 on the positive branch. The game's arctangent lookup limits the record line to slide yaw **0, 10, 20 or 31**. Facing is separate. If Mario was already facing directly backward relative to an earlier slide yaw between 0 and 397, and that facing survived the air update, the usual 512-unit adjustment snaps him directly backward again. Other starting facings need their own check.

The [main trace](../instrumentation/east-charge/observations.csv) returns on air quarter two at sample 3583. It leaves on ground quarter two at 3584, just 0.01220703125 units beyond the edge. The calculator checks eleven complete landing and departure pairs across two archived traces. The checks reproduce the recorded X coordinates with the air and ground formulas in `mario_step.c`. They do not run the game or certify all the conditions for every input.

**An extra air update matters.** The [oblique return](../instrumentation/oblique-982/README.md) at 3585 clears the lower column by 18/4096. Gravity has time to act. Mario lands on the next update at X −5743.940430 and Y 5/4096 below the top with **positive** X velocity +8.454833. That breaks both the single-update and westward-return assumptions. His next release has magnitude 399.817322. Other supports, altered wall pushes, delayed returns and later air steering remain open.

To reproduce from the PSS project directory, run the first command without `--check` first if the local static tables have yet to be generated.

```sh
node instrumentation/fast-reset/t11_static.js --check
node instrumentation/fast-reset/charge_strip.js
```

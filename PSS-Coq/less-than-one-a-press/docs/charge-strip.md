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
| 400.849 | 7.512075 | 1.866211 | 194 |
| 401 | 5.079340 | 1.261719 | 132 |
| 401.1 | 2.299071 | 0.571290 | 61 |
| 401.120727 | 0.989137 | 0.245606 | 31 |

Use the [westward return conditions](../instrumentation/oblique-limit/README.md), including incoming X velocity between −28 and 0, the ordinary front-plane air test, the specified steering and friction bounds, old and rotated speeds at least 300 and positive outgoing X. Require that the resulting horizontal velocity is used without modification, with positive Z for the yaw column. The table is a calculator consequence of existing [Rocq inequalities](../proofs/Oblique982.v). It adds no new Rocq theorem.

* Write `t` for steering sine and `r` for release speed. The intermediate bound `J` in `Oblique982.combine_bounds` and the squared speed error give `r² ≤ (401.125 − 3.5 t²)² + 0.25`. The calculator checks rational cutoffs for |t| in thousandths. At the record magnitude |t| must be below 0.037.
* In the positive-X direction, the rotation is largest if incoming X is zero, input strength is full and incoming Z is the plane maximum 400 + 1/4096. For an upper bound use the sine cutoff rounded up. Multiply the rotated X by at most 401 and divide by at least 300 in the game's order. The slope adds a nonpositive X term and the loss factor cannot increase positive X. The last ground quarter starts at X ≤ −5742 and adds the floor normal Y times X velocity divided by four. Round each step to binary32.
* The squared speed error and X speed below 16 give Z speed above 399 on the positive branch. The game's arctangent lookup limits the record line to slide yaw **0, 10, 20 or 31**. Facing is separate. If Mario was already facing directly backward relative to an earlier slide yaw between 0 and 397, and that facing survived the air update, the usual 512-unit adjustment snaps him directly backward again. Other starting facings need their own check.

The [main trace](../instrumentation/east-charge/observations.csv) returns on air quarter two at sample 3583. It leaves on ground quarter two at 3584, just 0.01220703125 units beyond the edge. The calculator checks eleven complete landing and departure pairs across two archived traces. The checks reproduce the recorded X coordinates with the air and ground formulas in `mario_step.c`. They do not run the game or certify all the conditions for every input.

**An extra air update matters.** The [oblique return](../instrumentation/oblique-982/README.md) at 3585 clears the lower column by 18/4096. Gravity has time to act. Mario lands on the next update at X −5743.940430 and Y 5/4096 below the top with **positive** X velocity +8.454833. That breaks both the single-update and westward-return assumptions. His next release has magnitude 399.817322. Other supports, altered wall pushes, delayed returns and later air steering remain open.

## Can the delayed landing carry him through wall 768 immediately?

**The two-air-update return works after the [slow wall approach](wall-charge.md). It needs another maneuver to get past 768.** At 4061 Mario slides off the edge into freefall. At 4062 the wall pushes him back onto the rail. In the wider of the two controller lines he can recharge and clear 768 on 4078.

| Controller line | Sample | Ground movement X | Stored slide X after the cap | Next air X | Next air Z | First tested Z | Result |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Delayed | 4061 | +8.411832 | +2.104599 | −0.158109 | +398.170654 | −1728.457275 | Caught |
| Wider | 4061 | +8.452197 | +2.112977 | −0.962776 | +398.238037 | −1728.440430 | Caught |
| Delayed, after recharging | 4075 | +0.156512 | +0.039039 | −1.147949 | +400.052643 | −1727.986816 | Clear |
| Wider, after recharging | 4077 | +4.337456 | +1.081996 | +4.295337 | +400.002350 | −1727.999390 | Clear |

The 4060 landing velocities along X were +8.454436 and +5.176506 respectively. The second line makes up the difference during the ground slide. The game copies the ground movement into `vel` before capping the stored `slideVel` vector. Freefall then recomputes both horizontal components from signed speed, facing and the new stick. Seeing +8.45 on the landing, on the next slide or in the escaping flight describes three different achievements.

### What Rocq establishes

* [DelayedExit.after_delay_checked](../proofs/DelayedExit.v) starts with the [two-update assumptions](../instrumentation/delayed-limit/README.md). For an initial backward departure of magnitude 300 through 401.126, two ordinary air updates and a qualifying 982 slide give a new magnitude below 400.678. If that slide leaves backward at magnitude at least 300, the next ordinary air Z velocity is **below 399.955**. This allows even independent full longitudinal and lateral input. For nonnegative Z velocity the first undisturbed radius-50 plane test at Z −1828 therefore accepts the collision. The [binary32 endpoint](../proofs/AxisSpeed.v) still accepts +400.000244140625. Negative Z travels away from this exit.
* [DelayedExit.recovery_checked](../proofs/DelayedExit.v) covers an ordinary backward freefall update after **any** release of magnitude 300 through **400.849**, even after more charging. For the normalized longitudinal and lateral inputs `q, t`, assume `q² + t² ≤ 1.000001`. The air speed loss is at least `0.8497 + 0.75 t²`, with rounding included. The lateral input also contributes up to about `10 |t|` perpendicular to the facing. Even together they cannot get the required Z. This gives a necessary speed threshold. The exact minimum depends on direction and input.
* [DelayedWindow.budget_checked and exit_window_checked](../proofs/DelayedWindow.v) keep both components of that same air update together. For release magnitude `r` between 400 and 401.126, `vx² + vz² < (r − 0.849)²`. If Mario clears this front plane toward +Z, then **|vx| < 8.45** for `r ≤ 400.938`. At `r ≤ 400.875428`, which includes the wider line's 4077 release, **|vx| < 4.577**. That line actually carries +4.295337. The result covers other facings as long as the stated direction-basis bounds hold.

The proofs use the ordinary backward branch of `update_air_without_turn` with no horizontal wind, a facing sine and cosine each in [−1, 1] with squared norm at most 1.000001, and the perpendicular basis used by the game. The [calculator](../instrumentation/fast-reset/charge_strip.js) checks the coefficient bounds at all 4,096 angle bins. Scaling each component by the same strength between zero and one and rounding to binary32 cannot increase its absolute value beyond the original binary32 coefficient. The Clight checks cover the relevant air expressions, front coefficients and query syntax. They leave branch selection, collision dispatch and controller access as separate questions.

### Where the physical wall matters

The **calculator** also checks the projected triangle. Start the first air update at X from −5742 through −5700, Y from −4000 through −3900 and Z −1828, with zero vertical velocity and |X velocity| at most 401. The first quarter probes X from −5842.25 through −5599.75. For the two probe heights, Y is between −3970 and −3750. The three edge expressions on triangle 768 are monotone in each coordinate separately. The smallest binary32 value over the rectangle corners is 5,632, safely inside. The wall spans cell (2, 6), which contains this entire X interval and Z from −1828 to −1728. This explains why the plane test matters on these two routes. This is a first-query check conditional on the ordinary static wall query. Additional pushes, movement beside the end of a wall, other vertical motion and interruptions need separate analysis.

### Could a faster recharge carry +8.45 east through the wall?

The following is a **conditional interval calculation** beyond the Rocq result. On the final recharge use the westward-return assumptions from the first table and require the slide to leave toward +Z. Clearing the wall on the next update requires magnitude above 400.849. This already bounds ground X speed by 7.512075. To cover extra steering in the air, also require facing to be exactly opposite the outgoing slide yaw, as on the two recharged departures.

From 400.938 through 401.126, the calculator checks 188 consecutive closed speed intervals of width 0.001. For each, it derives an upper slide yaw at the lower speed endpoint and allows every facing table bin up to that angle. Across **1,371 speed and facing combinations**, requiring **air X ≥ +8.45** forces **air Z ≤ 399.997522**. This upper estimate falls short of clearing the wall. It is a relaxed bound, with no claim that the highest value can be attained.

For a bin with nonnegative slide sine and cosine `u, w`, let `B` be the upper release magnitude minus 0.8497. Air X is at most `B u − side·w + 0.0002`, where `side` is the signed sideways input times ten after rounding. Achieving +8.45 requires `−side ≥ m = 8.45 − B u − 0.0002 > 0`. The same component works against Z. The calculator bounds |t| below by `(m − 0.000062)/10`, then bounds Z above by `(B − 0.75 t²) w − m u + 0.0002`. The interval operations round outward at scale 10¹². The rotation, edge crossing and yaw lookup use the binary32 calculations from the first table.

The same assumptions also exclude **air X ≤ −8.45**. The forward component contributes nonnegative X. Moving that far west therefore requires a sideways term of at least 8.4498 and `t ≥ 0.8449`. With slide yaw at most 194, the sine is at most 0.01841. Even granting a sideways term of 10.001 in Z's favor, Z is below 399.926.

An initial delay followed by a westward final return is covered at that final return. A **positive-X final landing**, a different facing relationship, other actions and different collision conditions remain open. The 8.45 benchmark comes from a [specific 1042 transport estimate](transport-1042.md). It is not a universal requirement for nim's T11.

To reproduce from the PSS project directory, run the first command without `--check` first if the local static tables have yet to be generated.

```sh
node instrumentation/fast-reset/t11_static.js --check
node instrumentation/fast-reset/charge_strip.js
```

To check the four table rows directly against the [controller calculator](../instrumentation/fast-reset/wall_delay.py), first export its `delayed` and `wide` cases with `--export`. Then run `node instrumentation/fast-reset/charge_strip.js --combined`. The two proof modules are included in `PSS.Proofs.MainTheorem.pss_speed_boundary` and use the standard PSS audit.

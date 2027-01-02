# Can Mario climb a different wall and keep a charge?

The slide checks the present floor, wall, velocity and facing. Starting in the finish room and breaking a box are irrelevant to the speed-four rule. The room supplied a slow, controllable approach and a long straight road. A different wall can be useful if Mario can get the same alignment there. [Controller examples](wall-carry.md) distinguish the measured approaches from possible wall positions elsewhere.

## The four speeds to watch

1. **Travel this update.** The game puts the slide components into horizontal `vel` before the cap. A ground movement uses that velocity, modified by the supporting normal, wall pushes and any interrupted steps.
2. **The overlay.** `forwardVel` records the signed speed before clipping. Its sign comes from facing versus travel direction. Mario can slide backward either uphill or downhill.
3. **The next ground slide.** The game limits the stored pair `slideVelX, slideVelZ` to about 100 when the current magnitude exceeds 100. The next ordinary slide steers and renormalizes this pair. The prior `forwardVel` can modify the loss factor when the player aims against the slide, but it does not supply the next pair's length.
4. **A slippery reflection.** When the ground step reports a hit and identifies the wall, the handler reads that stored pair. It multiplies its length by 0.9 and restores it to four if the result is smaller. It writes the new components into both velocity pairs. The displayed signed value survives this write. A glancing push can change position without performing this reflection.

On the [east controller run](../instrumentation/fast-reset/glance1067.csv), Mario gets four pushes at 1067 on sample 6700. The glancing result leaves a speed of 2.913. With a new stick on 6701, four pushes lead to a true reflection. The overlay reads **+1.870**, the stored vector is **(−1.138, −3.835)** with magnitude **4**, and Mario actually moved **+0.380 X, −1.560 Z, +0.222 Y** during that update. The push and the new velocity even point in opposite X directions. On 6702 he leaves the wall with speed **+2.973**, then turns back downhill on 6705.

On the [west approach](west-rhythm.md), a missed contact allows a 512-unit facing correction, then the next contact cancels it. On the bend the player arranges for facing minus slide yaw to be exactly −16384, a quarter turn that the usual slide facing correction skips. Both ways of aiming let Mario repeatedly spend part of four units of speed going uphill and restore the lost speed on the next qualifying hit. A curve can turn the wall away from Mario, a slope can push him away from it, and a flatter patch can let the slide stop before he gets another reflection.

## What happens if the player leaves the wall?

Merely steering away continues the slide. [On floor 778](slide-gate.md) the controller line without C-up reads −350.928 on its first butt-slide update, then −97.173 on the next. The C-up line retains −356.099 at the second sample by staying in **deceleration**. [That action](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072) takes one unit of speed away each update, builds the next vector from signed speed and facing, and can reflect on very slippery ground without applying the slide cap.

There are ways to use the large signed value before it is overwritten.

* **Leave the ground on the fast update itself.** The butt slide enters airborne butt slide and the stomach slide enters freefall. Ordinary air steering rebuilds horizontal velocity from `forwardVel` and facing, with extra drift in freefall. [Floor 985](relaunch.md) has a controller relaunch at +209.188. Earlier wall pushes can coexist with takeoff, but the final ground result selects either the air branch or the reflection branch. One cannot take both on the same update.
* **Switch actions before another ground slide.** A stomach slide at timer five can switch into a rollout with a fresh B press if `INPUT_ABOVE_SLIDE` is clear. The rollout sets vertical velocity to 30 and ordinary air control reads `forwardVel`. [The ordinary return road](belly-interrupt.md) kept that bit set throughout the measured climbs. Jumping from butt slide would require a fresh A press.

These exceptions motivate looking for a wall and an adjacent drop that correct position **during one high-speed movement** or a surface that permits a legal immediate action switch. The long, slow climb could instead position Mario for a separate charge. Neither idea establishes a continuous input route to nim's T11 or a global limit on climbing.

The relevant source is [update_sliding_angle and update_sliding](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L159), [common_slide_action](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1359), [stomach_slide_action](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1520), [air control](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L186) and [the two rollouts](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L1353).

## How much speed can a second ground slide use?

[WallHug.v](../proofs/WallHug.v) checks the JP and US code for the wall speed calculation and both pairs of velocity writes. Rocq proves two results about the scalar used to form the reflected vector, including the conversion to double, multiplication by the game's 0.9 and conversion back to single precision.

* Any finite stored speed from 0 through 4.44 becomes **exactly four**. This is a sufficient range. Only a speed below four gains from this rule.
* With finite pre-cap components within ±512 and a measured magnitude above 100, the reflected scalar is **strictly between 89 and 90.01**. This covers either sign on the display. It assumes that the wall handler receives the capped components.

The proof concerns local arithmetic and the shape of the generated code. It does not establish which branch a particular player will reach. To audit it and its connection to the main theorem, use the PSS project directory.

```sh
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.WallHug wall_hug_checked
```

The [rational calculator](../instrumentation/fast-reset/wall_hug.py) compares all 4,096 direction bins and all 1,126 static triangles in both generated JP and US maps. It allows a different direction for each slide. A controller has fewer choices.

| Quantity measured | Conservative upper limit |
| --- | ---: |
| Stored slide magnitude after the cap, before a reflection | 100.007250 |
| Stored slide magnitude after a slippery reflection | 90.009467 |
| Magnitude on the next ordinary slide after that reflection | 100.394308 |
| Magnitude on the next ordinary slide with or without reflection | 110.401976 |

The bounds include roundoff. They refer to the speed from the rounded sum of squares and square root. Wall pushes can change actual distance. The last two bounds apply before the next cap, including a slide that takes off on its next movement.

Start from a completed ordinary ground-slide calculation with finite horizontal slide components each within ±512 before its cap, including the charges studied here. Assume standard binary32 with round to nearest and gradual underflow, a normalized stick (magnitude divided by 32 no greater than one), the game's ordinary acceleration and loss factors, and no intervening writes except the slide cap and an optional slippery reflection. In particular, a new landing or action that supplies a different slide vector needs its own check.

* [LipBound.renorm](../proofs/LipBound.v) gives the cap a radius of 100.006. [ChargeLimit.speed_err](../proofs/ChargeLimit.v) allows an additional 0.25 in the **squared** magnitude. The calculator bounds both roundings of the 0.9 product and the products with sine and cosine. It allows four when the damped magnitude is smaller.
* For stored speed 20 through 101, [TwinPillar.rotated and renorm](../proofs/TwinPillar.v) bound steering and normalization by the old speed plus 0.14. The slope uses the largest acceleration constant of ten and an upper bound from every map normal. [SlideCarry.applied](../proofs/SlideCarry.v) allows 0.1 of error per axis for acceleration and loss. The old signed speed can affect loss. Even granting a positive old speed of 730, the adjusted negative cosine stays above −5 and the loss multiplier stays between zero and 1.001.
* Below 20, the calculator also covers a skipped normalization and a positive subnormal sum of squares using [the earlier short-vector argument](belly-rail.md#can-ordinary-sliding-build-up-to-17599), this time allowing slope contributions up to eleven per axis. The next speed stays below 58.
* The new components remain inside ±512 and the signed speed remains inside ±730. This allows the same bounds to apply again after every ordinary grounded slide. Neither a succession of glancing pushes nor a succession of true reflections saves a 250–310 speed charge across those updates.

This extension across repeated slides is a calculator argument using local Rocq inequalities. It does not certify complete controller histories. Run `python -B instrumentation/fast-reset/wall_hug.py` from the PSS project to repeat the check.

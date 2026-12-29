# Another way to arrive at Rory’s corner

**Mario can give up the +10 sideways component and still get the same flight in the calculator.** Change his facing as well. That opens a second way to land, since an airborne butt slide can steer right up to contact but always moves along its facing. The [original example](pin_shift_flight.md) used freefall on the last update.

This is a supplied landing. We still need a way to reach it from the PSS entry. The [calculator](pin_feed_actions.cpp) checks flight and box overlap, without running object interactions or collecting a star.

## Keep steering through the landing

In `mario_actions_airborne.c`, `act_butt_slide_air` calls `update_air_with_turn`. The latter writes both velocity components along the new heading. A freefall update would instead keep the facing fixed and add up to 10 sideways. At around 291 speed, that sideways component changes the direction of travel by roughly 358 yaw units. I tried moving that change into the facing itself.

For this to work Mario needs to have **already bounced once** during the current airborne butt slide. Otherwise he normally rebounds on 1541. With the earlier bounce recorded in `actionState`, a second landing puts him in `ACT_BUTT_SLIDE`. The moving-action initialization in `mario.c` leaves his speed and slide vector intact. On the next update `common_slide_action_with_jump` in `mario_actions_moving.c` runs `update_sliding`. The first ground movement gets the full velocity before the 100 limit on the stored vector matters. Leaving the road immediately starts another airborne butt slide with a fresh timer and available bounce.

| On floor 1541 at X 1494 and Z −2786 | Freefall example | Aligned example |
|---|---:|---:|
| Incoming forward speed | +291.015625 | +291.265625 |
| Facing | −23572 | −23216 |
| Sideways speed | +10 | 0 |
| First full slide stick relative to stored slide yaw | −3376 | −3376 |
| Departure after 894 and 1050 on quarter one, 894 alone on quarter two | +291.503235 | +291.580719 |
| Outgoing facing | −23421 | −23408 |
| Clearance at timer transfer | 500.698 | 500.796 |
| Final horizontal distance to box | 20.159 | 16.000 |

The aligned line uses the same subsequent full stick directions relative to facing. Use +13344 on air updates 1–18, +11760 on 19–40, +7904 on 41–56 and +12240 on 57–65. The rebound on 1585 occurs on update 40, and the third rise of a ground pound gives geometric overlap. I found 576 of 1,500 working integer landings, filling X 1489…1512 and Z −2788…−2765 at this one speed and facing.

Stored slide yaw can differ from current facing after airborne steering. With the aligned example fixed at X 1494 and Z −2786, **all 42 consecutive full stick direction bins from −3968 through −3297 relative to that stored yaw** worked. The calculator tried all 4,096 bins. This band exceeds the 287-unit spacing allowance for a full stick in [PinLanding](../../proofs/PinLanding.v). It gives room to compensate for the actual stored yaw and camera. Later controls still use ideal relative directions.

I also tried 43 incoming headings in steps of 16 from −23552 through −22880 and 257 speeds from 289 through 293 in steps of 1/64. All used zero sideways and the same −3376 first stick at X 1494 and Z −2786. Of the 11,051 combinations, 115 reached geometric overlap.

| Facing tested | Successful speeds on the grid | Count |
|---:|---:|---:|
| −23248 | +291.671875…+291.78125 | 8 |
| −23232 | +290.8125…+291.546875 | 48 |
| −23216 | +290.6875…+291.59375 | 59 |

## Could a last-minute change of action supply the original landing?

I checked the entire freefall rectangle. X is 1489…1512, Z is −2788…−2765, speed is +290.5…+291.5 and facing is −23600…−23569. The last poll has +9.5…+10 sideways and the earlier ones allow up to 10 either way. The [backward wall calculation](pin_turn_geometry.cpp) allows possible horizontal corrections in mesh order. A step that never moves horizontally due to an obstruction, a vertical correction before landing, an extra action change, liquid, wind or an object are outside these tests. All Y ranges below refer to the final position before snapping to the road.

* **Delayed freefall from a slide.** The timer in `act_butt_slide_air` and `act_slide_kick` needs more than 500 clearance. For Y −1965…−1940, granting each air quarter any velocity from −75 to zero vertically and requiring the last quarter to start above the road, the last three update starts are over 1541 with clearance below 175. The calculation checks both Y endpoints for every truncated X and Z in the boxes after the initial geometry pushes. The same floor at both endpoints also owns the interior because the height tests are monotone. This excludes switching into freefall that late for those approaches. It does not exclude staying in airborne butt slide through landing.
* **Jump kick with inherited A.** The B path through moving punch can start a jump kick when earlier slide and dive checks permit it. That sets +20 vertical speed, keeps the facing, applies the same unturned horizontal controls as freefall and can end in freefall land. For Y −1965…−1940 I checked 0…170 complete updates followed by 1…4 quarters. None of the 684 timing cases left a possible floor under the starting point, allowing one unit of vertical error at takeoff. Ordinary gravity is −4 per update with a −75 limit. After 24 full updates the net movement is already downward and all further updates are at the limit. Even 170 complete updates would require a starting height above every PSS floor. The check assumes starting on static support, no sustained aerial wall impact and no change in facing. A jump kick that hits a wall with `AIR_STEP_HIT_WALL` loses its speed.
* **Freefall B or Z.** B selects dive with a positive speed cap of 48 at initialization. Z selects ground pound and spends the horizontal speed. Neither carries the target velocity through the last few polls.

These calculator exclusions cover two ways of arriving with the stated velocity. Other actions and headings remain open. The aligned landing requires a separate [check of the approach after a rebound](pin_feed_inverse.md).

## Reproduction

In the PSS proof directory under Ubuntu-24.04 with the existing local mesh, run

```bash
p=$PWD
g++ -O3 -std=c++17 -fopenmp -ffp-contract=off -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_feed_actions.cpp -o build/pin_feed_actions
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_feed_actions")
```

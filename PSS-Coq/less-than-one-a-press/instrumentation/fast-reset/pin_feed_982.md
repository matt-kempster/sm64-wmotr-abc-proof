# Can the fast 982 returns feed the shifted landing?

**The first drops go uphill.** Even the closest heading misses the target by 19,376 yaw units, or 106.44°. On the six-bank calculation the downhill edge of the possible takeoffs is Z −2747.027832, already 17.972 units uphill of the nearest edge of the [working landing grid](pin_shift_flight.md). Once the feet leave the road, steering in ordinary freefall only increases that gap.

The [calculator](pin_feed_982.cpp) tracks the +291.015625 target at X 1494, Z −2786 with +10 sideways. For the larger screen it admits **any** initial positive speed that could reach +288.390625 in time, even with an arbitrary sideways component. The lower value is the slowest supplied overlap seen in the previous search. It is not a minimum for the game.

## Start with the saved inputs

From Kieran's opening and the floor 982 charge, the [JP checks](pinReturn.md) replayed 22 selected paths from the window warp, keeping A held or using no A throughout. The [saved sticks](pinReturn.pads) begin on 3585. The fast line labeled `fastDrop-4196` passes 1188 and goes into freefall at (1446.385, −1942.306, −2714.168) on 3686 at +304.384. Mario already has speed to spare, but he is west of the landing patch and facing uphill. The other positive fast representative, `fastDrop7978`, is east of the road and moving east. The two backward representatives travel uphill too. These are old replay checks. Everything below uses the static calculator.

| Set | First drops in file or scan | At Y ≥ −2024 | Could reach +288.391 by speed alone | Could reach +291.016 with ≥9.5 sideways | Possible first contacts among the broader positive set |
|---|---:|---:|---:|---:|---:|
| [Return bank](return_bank.h) | 217,819 | 213,343 | 56,873 | 53,590 | 0 |
| [Final walks](rory_approach.md) | 359,797 | 351,761 | 62,456 | 62,099 | 0 |
| [Six banks](turn-drop1191.cpp), retained high drops | 3,791,864 | 3,767,389 | 1,234,006 | 1,233,501 | 0 |

Do not sum these rows. They include repeats and overlapping histories. The first set uses 402,571 starts followed by the ground calculator through the first drop, unsupported ground, sample 3795 or preceding speed below 240 in magnitude. The second covers 1,381,711 starts including the final walk variants, with the same stopping rules. The third uses the earlier high-lip inventory from 15,254,833 starts. It retains first drops through sample 3750 from Y ≥ −3400 with speed magnitude ≥270. All three assume the modeled ground movement works up to the first drop. The calculation leaves unsupported continuations open.

## Why the new speed matters

The earlier [first-drop study](pin_after_drop.md) gave starts below +290 a speed ceiling of +291.049194. That was enough to reject the old +301.629 landing, but too generous to decide the new one. The new flight needs sideways movement too. If at least 9.5 of the possible 10 sideways units are used, the forward component is less than 0.32 of a full stick since 0.95² + 0.32² exceeds 1.0001. That allows only 0.48 of the usual 1.5 forward boost on the last poll. Grant the maximum forward boost on every earlier update, including motion through the first crossing below Y −2024. The resulting upper bounds for starts below +290 are +290.029205, +290.125061 and +290.179230 respectively. Even the largest misses +290.578125, the bottom of the separate fixed-input speed sweep. A different finish requiring less sideways velocity could change the comparison.

The broader screen groups rows at exactly the same Y and encloses their X, Z, speed and direction-table components independently. With vertical velocity initially zero it gives every air update ±1.5 forward acceleration and ±10 sideways independently. It checks the same two body queries, two quarter-step wall queries, floor and ceiling tests as [pin_after_drop.cpp](pin_after_drop.cpp). For the six-bank set all 472 groups clear those tests through the first crossing below −2024, in at most 30 quarters. Every group moves at least 196.625 uphill and 73.570 outward per full update. Neither a contact nor spontaneous freefall steering can turn them around in time under these assumptions.

A negative-speed drop cannot reach positive target speed in uninterrupted freefall. Even adding 15 for a dive and then 3.851 on every airborne update leaves all tested negative rows negative by the cutoff. From positive speed the dive caps at +48, and ground pound spends the speed. This calculation leaves a subsequent landing, recharge, different action or additional impulse open. It also assumes no wind, objects or vertical correction and a fixed facing after takeoff.

## What if a turn were available before the drop?

The [late input comparisons](pin_late_inputs.md) found no change in motion or action from 17,230 controller schedules around the turn. To see whether a turn alone would be worth chasing, I let the calculator change facing immediately **before** any one of the last twelve ground updates. It tries every 16-bit yaw once per update. The second pass also reverses the sign of the incoming speed for free. Both passes retain the position and speed magnitude and resume ordinary first-person deceleration. These are generous hypothetical changes. Neither demonstrates control over the facing in the game.

Each row in the table represents 786,432 trials per pass. Each trial stops at the first drop, an unsupported step, sample 3795 or preceding speed below 280 in magnitude. The speed column counts drops at Y ≥ −2024 that could reach +290.578125 or more with at least 9.5 sideways on the last input. Facing is the additional test of the −23600…−23569 sweep. It is applied immediately on leaving the ground. A later collision or action that alters facing would require another check.

| Original JP drop | Speed only, same sign | Also facing | Speed only, flip sign | Also facing |
|---|---:|---:|---:|---:|
| 3691 at −296.538, facing +29392 | 74,746 | 0 | 195,557 | 32 |
| 3686 at +304.384, facing −4196 | 205,119 | 0 | 101,861 | 0 |
| 3691 at −299.043, facing +24790 | 101,598 | 0 | 280,744 | 64 |
| 3688 at +302.784, facing +7978 | 193,829 | 0 | 131,121 | 0 |
| Total | 575,292 | 0 | 709,283 | 96 |

All 96 matches had already gone **west of X 1489**. For example, the +29392 history with the extra changes reaches freefall at X 1425.612, Z −2760, speed +296.537506 and facing −23572. The +24790 history can drop at X 1407.067, Z −2733.684, speed +299.042999 and the same facing. Their first freefall input will only take them farther west. Even lowering the speed gate to +288.390625 without the lateral requirement produced the same counts of matching headings. No ground update satisfied the landing rectangle, the facing interval and the +290.578125…+291.390625 speed interval together.

On 64 matching drops ordinary freefall has no possible contacts before crossing below −2024. For the other 32, the front wall 894 can still touch Mario at Z −2760. The second interval pass allows every potential glancing wall with a nonpositive X normal to move Mario anywhere between no push and the full two radii along its normal. It leaves any opposing wall, potential landing, blocking ceiling or departure from the map unresolved. All 96 cases reach below the cutoff without such an event. They cannot reach the target rectangle in this flight.

**Decision.** A single turn within those twelve updates, with an optional speed reversal, cannot produce a direct freefall with the stated speed and facing through this model. A new action with different movement, multiple turns, an earlier departure or a different route into the airborne finish can change this. This is a finite calculator result. It says nothing about a different finish that tolerates another yaw, a different facing and stored slide yaw, or a different flight that acquires the heading after the initial drop.

## Extend the turn back to the first saved walk

The `earlier` pass tries all 65,536 yaws before every available deceleration update on four verified approaches. Sample ranges are 3608…3691, 3612…3686, 3608…3691 and 3609…3688. The baseline prefixes come from the same walking banks as the twelve-update test. Each trial changes yaw once, optionally reverses the speed sign at the same time, and then lets the ground calculation choose subsequent reflections. This is an allowance for a direction change, not a demonstrated controller action.

The extended pass has its own ground update, `coast`. The older shared `motion.h` shortcut stops at a non-glancing contact ending in the finish area. In the game, `act_decelerating` in `mario_actions_moving.c` reads the class **before** the ground step. Here the floor is selected after the initial body pushes. The new pass reflects on the very slippery class and sets speed to zero on the other class. It also tests static ceilings and handles a blocked quarter before the next position is committed. It does not model dynamic objects, changes of action or a second input-controlled turn. The other archived surveys retain their original ground model.

| Direction change | Trials | Speed stops | First drops | Positive speed and facing candidates | Candidates already west of X 1489 |
|---|---:|---:|---:|---:|---:|
| Keep speed sign | 21,168,128 | 5,855,425 | 7,715,234 | 0 | 0 |
| Also reverse sign | 21,168,128 | 5,855,451 | 7,715,158 | 432 | 432 |

A first drop is screened at Y ≥ −2024, facing −23600…−23505 and potentially able to reach +288.390625, or facing −23248…−23201 and potentially able to reach +290.5. The latter is just a check for that direction in an **unturned** drop. The separate [airborne slide test](pin_feed_inverse.md) allows in-air turning. All 432 candidates remain outside the patch under the glancing-wall enclosure through the first crossing below −2024. No grounded state matched the landing bands, and none of the first-drop positions was already in the [low box-star region](../../docs/box-star.md).

No path stopped for lack of initial support in this rerun. Other trials reached the speed cutoff of 270 or the sample limit of 3795. This only exhausts the single change at these samples on these four prefixes. The 42,336,256 trials include the late samples, so do not add the twelve-update trial count again.

## Reproduce

The calculator uses the existing local surface table and controller archives. From the PSS proof directory in Ubuntu-24.04 run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_feed_982.cpp -o build/pin_feed_982
cd ../../../build/pss-tyler/corner-study
"$p/build/pin_feed_982"
"$p/build/pin_feed_982" six
"$p/build/pin_feed_982" turns
"$p/build/pin_feed_982" flip
"$p/build/pin_feed_982" earlier
```

The default command uses [return_bank.h](return_bank.h) and the local `rory-approach/drops` produced by [rory_approach.cpp](rory_approach.cpp). The six-bank command uses `high-lip/drops` produced with `turn-drop1191 --high-lip`. The turn checks recover the archived state of the last walking update from `sweep1184/seeds` and `joint3603/angles` or from `bend1200/bank`. They reproduce the drop times and facings for all four baseline paths before scoring any alternatives. No new emulator test was used.

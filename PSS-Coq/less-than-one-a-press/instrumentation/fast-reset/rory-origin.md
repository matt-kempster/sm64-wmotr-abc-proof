# Where could the freefall into Rory’s corner begin?

**There is a controller landing, a prepared pickup and a third example that bounces but misses.** These are three separate runs. Only the slow one has a known path from normal entry. The [replay inputs](rory_upper.md) give a good way to see what the slope does. The [fast attempts from 982](rory_approach.md) arrive facing away from the landing.

The [working freefall](../../docs/rory-pin.md) starts above the east side of the road, four updates before landing. It skips the long brake at Rory Coughlan’s guardrail. Walking that flight backward raises two different questions.

## Could we simply fall into the working setup?

[RoryApproach.checked](../../proofs/RoryApproach.v) rules out one large class in JP and US. Start on the projection of an upward-facing static triangle. Sum at least five complete air updates. On **each** update let the yaw range from −25088 to −7680, positive forward speed from 290 to 512, and sideways speed from −10 to +10. Even allowing the direction to change at every step, the generated single-precision components move Mario at least 180 units west each time. Allow a further 600 east in total, including any extra motion on departure, wall corrections and rounding. Keep vertical position within 100 of an ordinary fall from rest under gravity 4 with a cap of 75.

Then at Y between −1900 and −1820 he must have X below 2150. There is no Z requirement. At five updates he would need a starting X of at least 2450 to reach 2150, while the supports at the relevant heights end by 2378. The farther-east floors are high enough that Mario travels too far west on the longer fall. The proof checks the whole mesh and the direction tables. The motion and error bounds are hypotheses about a flight.

The 289 prepared starts all have Y −1863, X at least 2151.198 and vertical speed −20. An ordinary drop needs five gravity updates to get to −20. All 289 therefore fail this approach test. An earlier turn outside the stated range, a different way to acquire vertical speed or a different touchdown could avoid it. The theorem is part of `pss_speed_boundary`.

## Could we skip the start and land directly?

[rory_origin.py](rory_origin.py) checks an intentionally generous box around the corner, X 1456–1520, Y −1945 to −1938, Z −2811 to −2750. All 63 camera-adjusted pickups in the prepared grid fit inside it at touchdown. Their X coordinates range from 1468.003 to 1510.004. These are observations, not necessary conditions for a star.

For a separate **finite geometry calculation**, take a point on one of 467 static floor triangles. On the final supported quarter allow 40–120 units toward decreasing X and independently 40–120 toward decreasing Z. During freefall allow each component to cover 180–310 per full update, divided by four each quarter. Include the landing quarter. Start with vertical speed zero, subtract four after each update, and cap the fall at 75. Allow the floor to lift Mario by up to 80 on landing. Allow two units of coordinate error in X and Z, one in Y, and an additional net horizontal correction budget on each axis over the trip.

The script projects the possible starting box and each triangle onto six axes. A disjoint interval eliminates that triangle. It stops once the smallest possible X exceeds 8192 and increases forever. An overlapping interval merely keeps a candidate.

| Extra correction per axis | First air quarter count past X limit | Candidates left |
| ---: | ---: | --- |
| 1 | 149 | None |
| 100 | 152 | 1220 and 1541 for 1–3 quarters, 1584 for one |
| 200 | 154 | 1220 and 1541 for 1–5 quarters, 1584 for 1–3 |

That leaves a very short way back. Take the last ground step off the side, then let the rail catch Mario almost immediately.

## Does the rail catch him?

[rory_quick.cpp](rory_quick.cpp) models a final ground quarter, the two geometry checks before the next action, then up to four air quarters with zero vertical speed, wall pushes and floor queries. It tries a centered stick and 16 ideal full-strength directions. It omits ceilings, ledge grabs, other action changes and camera-to-stick quantization. This makes it a way to pick tests for JP Wafel. None of its counts amount to a controller proof.

* At +307.030884 and yaw −24368, the grid in steps of 1/16 on X 1456–1560, Z −2860 to −2700 had 1,090,648 drops. All 18,541,016 first-air trials missed a landing.
* Aim the first ground quarter just beyond the edge at X 1454.99, 1455.25 or 1455.99 before wall pushes. For seven starting Z values near the corner, integer speeds 280–400 and yaw −27392 to −21248 by 16, 3,453 of 3,247,017 trials landed on 1541. The highest **sampled drop speed** was +289. This is not a universal maximum.
* Reuse the 351,761 projected first drops from 982 at Y ≥ −2024. Across 5,979,937 first-air trials, 259,446 had a wall correction and 1,830 landed somewhere. None landed on 1541. The separate controller replays in [the approach report](rory_approach.md) check ten specific paths.

## A short fall that actually bounces

[rory_short.py](rory_short.py) supplies **one hypothetical grounded pose** in JP Wafel at (1507.676514, −1940.01123, −2760), already decelerating at +290 with yaw −24400 and the camera request active. There is no known way to get this state from the window. All later changes come from the pad. The labels align with the working finish.

| Sample | What to do | Result with inherited A |
| --- | --- | --- |
| 152 | Center with C-up | Drop at +289 onto the void side of X 1456 |
| 153 | Release C-up and steer (106, 62) | Walls 893 and 1050 catch Mario at +287.078 on 1541 |
| 154 | (−119, −25) | Airborne butt slide at +286.419 after 894 → 1050 → 894 → 1050 → 894 → 894 |
| 155–183 | Aim 15360 yaw units to the side relative to facing | Turn across the slide |
| 184–193 | Reduce the offset to 12288 | Bounce on 1585 at +243.816940 and vertical +37.5 |
| 194–215 | Aim to finish the turn near yaw +1100 | The gap peaks at 474.876709 on 209 |
| 220 | Try Z after centering | Still in airborne butt slide. No ground pound |

Using (0, −120) on 154 gives the working example’s four pushes, but only +276.118. Reversing both speed and facing at the start nearly duplicates the catch at −286.078. The same (−119, −25) then gives a stomach slide. Of the first inputs of 30 movement sequences, that negative branch gave 27 stomach slides and three freefalls. The positive branch gave 21 grounded and nine airborne butt slides. Both A histories agree through this launch. With A up, the faster positive example has only 113.002 clearance on 209.

Of 408 two-part turns after the +286.419 launch with inherited A, 59 remained in the airborne slide through 215. The others changed action before 193, including some early freefalls over the wrong part of the course. The reported 474.877 is the highest measured clearance **after the scheduled bounce on 1585** in this grid. The game checks for a gap strictly over 500 once the airborne slide timer exceeds 30. The Z input cannot ground-pound while this slide continues.

## Can better steering after the bounce fix this?

The [Rocq clearance bounds](../../proofs/RoryApproach.v) say **no while these conditions hold on 1585**. The entire face drops 456 units in 4825 units of positive Z in both JP and US. Let n count full updates since the bounce, up to 29. Suppose vertical rise is at most 37.5n − 2n(n−1). Allow up to two extra units in the gap above the exact plane, including rounding, starting offset and other corrections. The floor projections at the bounce and at the check must both be on this triangle.

| Maximum cumulative Z travel | Proven clearance |
| --- | --- |
| 245n + 0.08n(n+1) | Strictly below 497 |
| 247n + 0.08n(n+1) | Strictly below 500 |

These travel allowances correspond to pointing the whole speed downhill and gaining 0.16 on every update. No yaw constraint is needed. At n = 29 the floor’s total height span forces the estimated gap negative, so the flight cannot continue that long above this face within the assumptions. The build and assumption audit passed for all 62 PSS modules with the same six allowed foundations.

Of the 59 turns that stayed in airborne butt slide through 215, **54** bounced on 1585 at 193. The fastest bounce speed was +246.987473. In the JP checks the tighter inequalities held for every successive full update over 1585, 18 updates for 47 runs and 19 for seven. The other five turns bounced on 1417 at 192 and reached at most 464.866 clearance after bouncing through 215. The 1585 theorem does not apply to those five. Even for 1585 the result leaves open earlier changes, a lower floor or a push that breaks a displacement bound. It does not establish an unconditional minimum launch speed.

## Can a controller change the approach at 1188?

The +304.311 run from 982 turns at 1193 on 3670, then at 1188 on 3676. Its westward velocity after 1188 looks promising. Its other component is +289.077 toward increasing Z, which takes it back **up** the slide. From 3681 to 3685 walls 1049, 1048 and 1050 guide Mario along the rail. At 3686 he leaves the road and keeps moving uphill.

[rory_1188.py](rory_1188.py) starts one of 30 variations at each sample from 3668 through 3686, then centers the pad. In all 570 cases per A history the action, XYZ position, velocity, speed, facing, floor and wall pushes matched the reference through the drop. This compares the movement data, not the entire game state. The first-person request and flag remain active on the reference. A different path into 1193 or a way to leave that action earlier would be worth testing. Repeating these last-second inputs would not.

## Reproduction

From the workspace run `python -B` on `rory_origin.py`. Use the JP Wafel Python and Kieran’s opening from [the approach report](rory_approach.md) for `rory_short.py build/pss-tyler/into1044/fast44.m64 --sweep`. Omit the flag for the selected turns only. Use the same Ubuntu-24.04 build settings and local surface table as the approach report for the geometry tests.

Run `rory_1188.py build/pss-tyler/into1044/fast44.m64` with the same JP Wafel Python for the 1193 and 1188 comparison.

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/rory_quick.cpp" -o build/pss-tyler/rory-approach/quick
cd build/pss-tyler/corner-study
../rory-approach/quick ../rory-approach/drops
../rory-approach/quick
```

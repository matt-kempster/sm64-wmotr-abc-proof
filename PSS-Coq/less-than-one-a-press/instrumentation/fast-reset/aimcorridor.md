# A different launch into the same 1585 rebound

**Mario can leave floor 1220 on the first quarter and reproduce the recorded rebound exactly in the calculator.** Wall 894 alone does the job. This part of 1220 is next to Rory’s corner, far from the eight boxes near the upper arch. We still need to get there in the right state.

## What we kept fixed

Use the [JP run from the supplied 1601 rebound](spent1541_jp.md). Its fresh grounded slide starts with +291.2647399902344, facing −23215 and stored slide yaw +32573. The velocity points along the facing. With full stick at −3376 relative to stored slide yaw, the slide update gives velocity (−227.919678, −181.855438), speed +291.579803 and facing −23408. On departure vertical speed, air timer and bounce state are zero.

In the air use full stick relative to facing at +13344 for 18 movements, then +11760 for 22. Facing increases by 491 per movement, then by 463. The calculator matches the recorded X, Y, Z, speed, facing and selected floor after every one of the 40 movements on the original line. Its second quarter on movement 40 gives X −6819, Y −4155.064453125, Z −497.40478515625, +259.4929504394531, facing −4384, vertical speed +37.5. The timer is 40 and the first bounce is spent.

This is the endpoint of our new tests. The earlier recording collects the star from there. We have not replayed a new launch on JP. A matching calculator state leaves camera, stored fields, object timing and actual stick quantization to verify.

## Nine small patches that work

Every row assumes a fresh grounded slide with the inputs above. Y must equal the static surface height at the X/Z query. The right endpoint in X is excluded and the left endpoint in Z is excluded because floor coordinates truncate toward zero.

| X on 1220 | Z on 1220 | Integer query cells |
| --- | --- | ---: |
| [1470, 1471) | (−2788, −2783] | 5 |
| [1471, 1472) | (−2786, −2783] | 3 |
| [1472, 1473) | (−2784, −2783] | 1 |

All **301,989,888** binary32 X/Z pairs in those nine cells pass the static floor and overhead tests, the incoming air wall clearance test and the initial grounded body checks without a prior hit. All immediately exit on quarter one with the 24 and 50 radius checks both hitting 894. The code compares airborne launches after the ground move and reuses the flight result for *identical* launches. Each cell required 8,192 different flight evaluations. All matched the rebound above. This finite calculator test does not establish an incoming flight.

For example, X 1470, Y −1942.705078125, Z −2787.5 gives an airborne position of (1413.30164, −1942.70508, −2760). The recorded second-quarter launch from 1541 reaches (1423.17859, −1942.60535, −2760). The final wall straightens out the X difference and the floor sets Y on landing. These two starts both keep the important Z coordinate.

## Other launches

The [half-unit grid](aimcorridor.csv) lists 8,713 successful starts out of 206,949 launches. Each row records a run of consecutive X samples separated by 0.5, including both endpoints at the stated Z. The search used X in [1400, 1750), Z in [−2890, −2500) on 1220 and 1541. Their identical surface normals give the same slide motion. Every sampled start passed the clearance tests above.

| First floor | Final support | Quarter 1 | Quarter 2 | Quarter 3 | Quarter 4 |
| --- | --- | ---: | ---: | ---: | ---: |
| 1220 | 1220 | 36 | 0 | 0 | 0 |
| 1541 | 1220 | 0 | 48 | 47 | 48 |
| 1541 | 1541 | 420 | 2,712 | 2,675 | 2,727 |

The original paired hit on 894 and 1050 works, but it is optional. For example, starting at X 1640, Z −2653 on 1541 takes three quarters to reach the edge on 1220 and exits on quarter four after the two radius checks against 894 alone.

## How we looked for other last supports

The [calculator](aimcorridor.cpp) reverses the recorded airborne velocities for each possible contact quarter on movement 40. It places the last unsnapped Y between −4234 and the recorded floor. This includes the 78-unit floor-query allowance and truncation. The inverse retains no-contact positions plus possible preimages from both wall tests on each air quarter and both body tests at the start of each movement. It adds 0.001 rounding allowance per axis per reversed quarter. The recorded positions lie inside every movement box on the second-quarter branch.

Reversing the final grounded quarter with the fixed vector and floor normal Y anywhere in [0, 1] gives X above −5026 and Y in [−2032, −1895] on every branch. This removes the two high roofs 759 and 760. In the remaining height band we tried each half-unit X/Z support sample on 888, 889, 895, 1043, 1046, 1047, 1180, 1181, 1220, 1541, 1583 and 1584. This last-quarter test grants the motion vector even on different slopes and checks the floor and drop. Only 1220 and 1541 reproduced the rebound on the grid. This is a finite test with a fixed airborne schedule. Other sub-cell positions, motion vectors, action changes, lost quarters and steering schedules remain open.

## Varying the earlier supplied bounce

We shifted the supplied 1601 rebound by half-unit increments over X offsets −30 to +165, Z offsets −10 to +145, adjusting Y to floor 1601. We kept +305.363312, yaw +32573, vertical speed +4 and the first bounce spent. Use direction bin +4096 on updates −32 through −12 except +4112 at −25 to match the recorded turn. Then use +16384 through −1.

This produced **265** 1541 starts that leave on quarter one and **2,304** that leave on quarter two, all reproducing the exact 1585 rebound. For example (4553.2959, −406.590088, 5937.43066) on 1601 lands at (1473.51599, −1942.30603, −2783.979) on 1541 and immediately exits. No shifted start in that sweep gave a working 1220 landing. The original obstruction to reaching the earlier 1601 rebound still matters.

## Reproduce

Use Ubuntu-24.04 in the PSS proof directory with the existing static table and recorded JP aim trace. The optional final argument `dense` includes the exhaustive nine-cell pass.

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  "$src/aimcorridor.cpp" -o build/aimcorridor
(cd ../../../build/pss-tyler/corner-study && "$p/build/aimcorridor" \
  ../direct1597-rom/aim.csv "$p/build/aimcorridor.csv" dense)
cmp build/aimcorridor.csv "$src/aimcorridor.csv"
```

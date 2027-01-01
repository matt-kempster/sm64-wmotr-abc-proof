# The first new turn beats the old speed

**+269.942230224609375 works at some points on the 1033 patch.** Mario can also finish from **all 66,177 points** at +269.96209716796875 with a different program. These are conditional calculator results. We still need a controller history from the PSS window that gets Mario to a compatible point with the right movement and camera history.

The [earlier minimum](t11-bend.md) of +269.956878662109375 remains exact for signed ground turns through +2767. The first bin beyond it works more slowly by 0.0146484375. We have no proof that this is the last improvement.

## Which speeds are we comparing?

Measure incoming speed immediately before the uncapped grounded butt slide. The turn is relative to stored slide yaw −14480, with landing camera +992. The speed at which a ground input can take off **somewhere** on the patch can be lower than the speed at which it can complete the pickup.

| Realized turn and raw stick | First full-stick takeoff anywhere | Incoming speed for this finish | Successful starting points | Worst radius, rounded up | Most wall correction, rounded up |
| --- | ---: | ---: | ---: | ---: | ---: |
| +2776, (−128, −51) | [269.882415771484375](t11-turns.md) | 269.942230224609375 | 300 | 116.974274 | 58.785158 |
| +2821, (−121, −49) | [269.65972900390625](t11-lip.md) | 269.96209716796875 | 66,177 | 116.996155 | 60.590821 |

The gaps above takeoff are +0.059814453125 and +0.3023681640625 respectively. The second comparison includes the extra demand to work at every position. Its speed improves the previous whole-patch result by 0.033477783203125.

Both programs use a fourth-quarter launch, pass west of pillar 1393, rebound on 1417 on air movement 33 quarter four, switch to freefall over 1585 on movement 48 and use Z after 58 air movements. The negative `gap` in the [saved output](../instrumentation/fast-reset/t11-positive.txt) is the smallest signed clearance margin, 500 minus distance above the floor. It goes negative at the end of movement 47. That is what triggers freefall on the next movement.

## Why six successes can mean just one route

At the low-X, high-Z corner (680.3255615234375, −2348.819091796875, −5775.39453125), the slower program leaves at +270.915649, facing −13819. Its final position is (−6399.9375, −4390.62988, 5653.9834). Reduce incoming speed by one binary32 step to +269.94219970703125 and the same program misses. On movement 22 Mario ends at X −4894.99951 instead of −4895.00098. An extra wall correction leaves Z at −3301 instead of −3253.7832, costing about 47.217 units.

At this corner and the successful incoming speed, the [calculator](../instrumentation/fast-reset/t11_positive.cpp) tried all non-neutral raw stick pairs that give a signed ground turn of +2768 through +32767. It held the 58 subsequent sticks fixed. A second check requested the same relative directions on each air movement and rounded them to available sticks again.

| Ground stick | Raw pairs | Distinct angle bins | Fourth-quarter exits | Pickups with frozen air sticks | Pickups with directions rounded again |
| --- | ---: | ---: | ---: | ---: | ---: |
| Partial | 7,372 | 1,618 | 2,334 | 0 | 0 |
| Full | 23,294 | 1,819 | 18,598 | 6 | 6 |

All six frozen successes occupy the same ground bin, +2768 through +2783. They feed identical direction-table values to the slide update. A controller search should count distinct incoming states and continuations before estimating how many different chances it has. Another air program, speed, point or camera history can change these results.

## What the calculation covers

The starting patch has X from 680.3255615234375 to 680.3568115234375 and Z from −5775.45703125 to −5775.39453125 at Y −2348.819091796875. Incoming horizontal velocity follows facing −13863. A is inherited, with no new press. The ordinary one-rebound class allows at most 116 units of cumulative horizontal wall correction through the rebound and none later. Freefall requires a live floor. The early [BBMaths pickup check](box-star.md) uses the strict radius 117 and low ground-pound interval −4424 ≤ Y < −4370.

The search ranks early inputs by speed and where Mario passes the pillar. A backward calculation ranks later steering by projected displacement. It joins those candidates at the same facing on air movement 22, then varies pairs of air inputs while keeping the yaw at either end of each change. Rankings are approximate. The final checks recompute every quarter from the landing, including collisions, action timing and pickup, with no position or velocity substitutions.

For each program, the checker freezes both the realized relative directions and the raw sticks projected under the archived camera yaws. It tries every binary32 speed from the corresponding full-stick takeoff bound to the reported value. Every smaller speed misses at the named corner for the first program or at least one required corner for the second. At the reported speeds it checks the entire patch under both interpretations. This gives a fixed-program minimum at the named corner and a separate fixed-program minimum for the whole patch. The first check does not exclude a slower success at another point. Other air programs, rebound timings and ground choices remain open. These are external finite checks under the [existing movement assumptions](t11-road.md), without an emulator or a new global Rocq theorem.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) from the PSS project directory in Ubuntu.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O2 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/t11_positive.cpp" -o build/t11-static/t11_positive
cd build/t11-static
csv=../../instrumentation/fast-reset/t11-waiting.csv
./t11_positive "$csv" > ../t11-positive.txt
diff -u --strip-trailing-cr ../../instrumentation/fast-reset/t11-positive.txt ../t11-positive.txt
```

For the optional search, the following commands show the two joins and the corresponding refinements. The default verification above uses the resulting directions at the lower adjacent-speed thresholds.

```bash
./t11_positive "$csv" joined 2768 269.951
./t11_positive "$csv" joined 2816 269.989
./t11_positive "$csv" refine 269.943
./t11_positive "$csv" refine 269.963 wide
```

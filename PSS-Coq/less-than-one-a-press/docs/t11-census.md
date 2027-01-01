# Checking the flights into floor 1033

**At +284 or faster, none of the 571 groups has a direct overlap with the target patch.** Allow an intermediate landing and immediate relaunch, and 20 groups still overlap. Those 20 are possibilities left by a generous calculation. No continuous controller route has emerged.

That result applies to the +284 test only. We can now [finish from a +271.25 landing](t11-further.md) at the very same spot, which makes it important to test the cheaper approaches too.

## What survived at +284

We started with the two [sets of possible first takeoffs](t11-reopen.md). The 27 original groups cover 44,657 projected entries in 253 tiles. The 544 additional groups cover 227,458 projected entries in 6,134 tiles. Each tile count is per group. Different groups can share the same physical space.

| Test | [Original](../instrumentation/fast-reset/flight-original.csv) | [Additional](../instrumentation/fast-reset/flight-extra.csv) |
| --- | ---: | ---: |
| Possible first takeoff | 27 | 544 |
| Possible direct arrival on 1033 | 0 | 0 |
| Possible intermediate landing | 9 | 51 |
| Then a possible immediate takeoff | 6 | 25 |
| With support within 100 vertical units | 6 | 25 |
| With support farther below, allowing remote sliding | 6 | 22 |
| Second flight overlaps the requested landing | 5 | 15 |

The near and remote cases can overlap. They describe the support selected after Mario's body touches the walls. A remote slide uses the slope of a selected floor far below him. No group here relied exclusively on remote support to pass the takeoff test. The second flight pools both types and cannot tell us which type led to an overlap.

The five original groups are **33, 34, 35, 37 and 53**. The other fifteen are **1268, 1269, 1285, 1300, 1309, 1311, 1312, 1418, 1464, 1465, 1490, 1491, 1560, 1561 and 1608**.

## How to read the calculation

The [calculator](../instrumentation/fast-reset/flight_census.cpp) targets yaw −13863 at Y −2348.819091796875 on the [1033 landing patch](t11-middle.md). Each leg allows up to 30 airborne butt-slide movements, with a direct landing or one flat-floor rebound. The first takeoff and any intermediate takeoff each use a single grounded slide, with the usual drop of over 100 units. It grants generous position, steering and speed ranges. It does not cover other movement actions, additional relaunches or later freefall approaches.

The check tracks walls at each quarter-step. If an impact would end the slide for the entire allowed heading range, Mario can still land later in that very update. The affected branch cannot simply keep sliding through the next airborne update. If a wide cell admits too many contact combinations, the calculator allows optional wall corrections without ruling anything out on impact angle there. This happened 5,228 times in the original sweep and 711,747 in the additional sweep. These are internal checks, not distinct impacts or controller sequences.

The stored first takeoff tiles are 16 units wide. This sweep pools them on 64-unit support tiles and joins possible middle departures before the final leg. Within each landing time it checks the selected slope, turn, speed gain and takeoff edge. After pooling, a peak speed and a position may belong to different histories. The second-leg timing shown in a row is the first overlap found. A zero first-landing time indicates pooling. The hard contact columns count tests, including branches on which a later landing remains possible.

## Independent checks

The [Python checker](../instrumentation/fast-reset/flight_census_check.py) verifies group identities, source totals, tile extents, table coverage, landing order and separate necessary speed, steering and vertical conditions. It checks every original and additional group. It does not duplicate the wall traversal or prove the C++ calculation in Rocq. [RailAll](../proofs/RailAll.v) certifies conditional arithmetic for ordinary flights and the assumed intermediate gain. The speed tests below deliberately ignore horizontal position and walls.

| Minimum arrival tested | Original, direct | Original, two legs | Additional, direct | Additional, two legs |
| ---: | ---: | ---: | ---: | ---: |
| +290 | 11 | 27 | 2 | 115 |
| +284 | 13 | 27 | 15 | 176 |
| +275 | 13 | 27 | 60 | 241 |
| +271.25 | 13 | 27 | 81 | 278 |
| +246.806 | 13 | 27 | 181 | 436 |

## Reproduce

From the PSS proof directory with the [static tables](rail-all.md#reproduce-the-result), choose fresh output names. The speed argument uses thousandths. The last two arguments pool intermediate launches and enable the wall interruption check.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O2 -DRAIL_SUPPORT_TILE=64 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/flight_census.cpp" -o build/t11-static/flight64
(
    cd build/t11-static
    ./flight64 ../../instrumentation/fast-reset/reopen-fine105.txt ../check-original.csv 284000 0 1
    ./flight64 ../../instrumentation/fast-reset/reopen-extra105.txt ../check-extra.csv 284000 0 1
)
diff -u "$f/flight-original.csv" build/check-original.csv
diff -u "$f/flight-extra.csv" build/check-extra.csv
python3 -B "$f/flight_census_check.py" --prices 246806 271250 275000 284000 290000
```

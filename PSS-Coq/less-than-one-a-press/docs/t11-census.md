# Checking the flights into floor 1033

**[Follow-up at +268.246](t11-arrival.md)** The broad two-flight overlap count rises from 52 to 55. Group 50 and group 1300 were also rerun separately. The [original](../instrumentation/fast-reset/flight-268246-original.csv) and [additional](../instrumentation/fast-reset/flight-268246-extra.csv) tables add groups 1136, 1148 and 1149. The stronger backward calculation excludes the specified ordinary landing across the exact +268 to +269 target. An overlap in these tables alone gives no route through that landing.

**None of the 571 saved groups gives an ordinary direct flight into this 1033 patch, even at +246.806 or faster.** That threshold is just below the [least speed for even one fourth-quarter takeoff](t11-lip.md). Lowering the cost of the final flight cannot rescue a single uninterrupted approach from these groups within this model. The target remains a small patch at one heading. Other positions, headings and actions are open.

Allow an intermediate landing and immediate relaunch, and **52 groups still overlap at +270.480**. They are possibilities left by a generous calculation. [Later finishes](t11-routes.md) on the same patch work below +270 in the calculator. There is no continuous controller history delivering one.

## What survived at +270.480

| Test | [Original](../instrumentation/fast-reset/flight-270480-original.csv) | [Additional](../instrumentation/fast-reset/flight-270480-extra.csv) | Total |
| --- | ---: | ---: | ---: |
| Possible first takeoff | 27 | 544 | 571 |
| Possible intermediate landing | 9 | 87 | 96 |
| Then a possible immediate takeoff | 6 | 61 | 67 |
| With nearby support | 6 | 61 | 67 |
| With remote support | 6 | 58 | 64 |
| Second flight overlaps the requested landing | 6 | 46 | 52 |

This includes all 20 groups that survived at +284 and 32 more. Among the original groups, 50 joins 33, 34, 35, 37 and 53. The additional set now includes 1812, 1813 and 1816 starting on 1583. The direct columns in these tables precede the tighter collision checks below.

The full sweep assumes at least +270.480, which covers the +2624 program. It is about 0.271 above the +2768 whole-patch threshold. We cannot use it to exclude all other two-flight cases for cheaper finishes. The [separate budget check](#independent-checks) leaves at most **230 groups** for an arrival at +270.209 or faster, using only exclusions that still apply there. This count does not extend to finishes below +270. A group surviving either check may fail once speed and position must come from the same takeoff.

## Would a known minimum help a controller search?

Yes. If the fastest possible arrival for a whole group falls below the required speed, we can stop searching that group for this finish. Even then, a faster arrival can miss the rail. Mario must reach a working point with the right velocity, action, facing, slide angle and camera, all on the same history.

There is also overlap between the groups themselves. Consider only the 52 two-flight candidates at +270.480. The [census checker](../instrumentation/fast-reset/flight_census_check.py) counts 192 starting tile entries but just 73 distinct combinations of floor and 16-unit map tile. **49 of the 52 groups share at least one such tile with another group.** Twelve include tile 605366 on 1509. Groups 34 and 35 have overlapping heading ranges when pooled across their starting tiles, while group 37 points in a different direction. The tile count describes the starting regions attached to these groups. It cannot identify which individual points gave the overlap on the second flight.

So a common obstruction can eliminate many candidates together, as the direct-flight checks illustrate. A shared tile alone cannot eliminate any. For a controller search, keep distinct approaches whenever their heading or other movement conditions differ. The counts do not measure the chance of a pickup.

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

## How much changes if we ask for much less speed?

For the [27 original groups](../instrumentation/fast-reset/flight-lower-original.csv), we relaxed the arrival requirement to **+246.806**. This deliberately grants more freedom than the demonstrated finish. The calculator now leaves **six** two-flight possibilities, with group 50 joining the earlier five. Two groups also appear to allow a direct landing. The [tighter direct test](../instrumentation/fast-reset/flight_direct.cpp) keeps each possible landing time and first rebound time separate. It tracks 512-unit heading bands through 16-unit support tiles. Both direct overlaps disappear.

| Original group | Compatible timings before horizontal checks | [Direct overlaps after refinement](../instrumentation/fast-reset/flight-direct-original.csv) |
| --- | ---: | ---: |
| 37 | 98 | 0 |
| 53 | 138 | 0 |

The independent check reconstructs all 236 timing rows from the saved height, speed and heading bounds. A zero rebound index means a landing without a prior bounce. This closes the ordinary **direct** path into this patch from the original 27 at the looser threshold, subject to the movement assumptions below.

For the **544 additional groups** the pooled direct check leaves [11 at +270.480](../instrumentation/fast-reset/flight-direct-270480.csv) and [18 at +246.806](../instrumentation/fast-reset/flight-direct-246806.csv). The cheaper set contains all eleven of the more expensive set. Across those eighteen groups [2,379 timings](../instrumentation/fast-reset/flight-direct-extra.csv) meet the relaxed vertical and speed tests. Four reach the patch with 512-unit yaw bands. All start on 1510 and land without an earlier bounce.

| Additional group | Landing update | Upper speed budget | Overlaps after keeping 16-unit yaw bins | After finer check |
| --- | ---: | ---: | ---: | ---: |
| 1300 | 2 | +282.260 | 0 | 0 |
| 1301 | 3 | +255.354 | 384 | 0 |
| 1302 | 3 | +255.430 | 5 | 0 |
| 1303 | 3 | +253.992 | 0 | 0 |

The [short-flight check](../instrumentation/fast-reset/flight_short.cpp) separates each initial tile, half-unit range of launch speeds and sequence of 16-unit heading bins. It allows a speed loss of up to 3 per air movement, which exceeds the ordinary maximum loss of 2.85. For the last [389 possible overlaps](../instrumentation/fast-reset/flight-short.csv) it keeps each starting X/Z unit square separate and splits subsequent speeds into half-unit intervals. Every overlap disappears. These counts cover calculator cells rather than distinct controller inputs.

**Two-flight follow-up at +246.806** covers all 27 original groups and [134 of the additional 544](../instrumentation/fast-reset/flight-lower-partial.csv). Those 134 are the saved survivors with IDs 105–216 or 1307–1685. They allow 67 potential intermediate landings, 50 potential relaunches and 39 pooled two-flight overlaps. The other 410 extra groups have been checked at +270.480 and +284. Do not infer a complete two-flight count at the lower price from this subset.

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

We can reuse the +246.806 checks without assuming that a more expensive test still applies. Exclude groups already missing under that generous limit, keep all the untested ones, then require the speed, steering and height budget for the new target. This gives **upper counts** on potentially useful two-flight groups. It does not rerun the collisions.

| Arrival required | Original, at most | Additional, at most |
| --- | ---: | ---: |
| +246.806 | 6 | 348 |
| +252.10 | 6 | 337 |
| +252.663 | 6 | 337 |
| +269 | 6 | 234 |
| +270 | 6 | 224 |
| +270.209 | 6 | 224 |
| +270.25 | 6 | 224 |
| +270.48 | 6 | 221 |

## Reproduce

From the PSS proof directory with the [static tables](rail-all.md#reproduce-the-result), choose fresh output names. The speed argument uses thousandths. The last two arguments pool intermediate launches and enable the wall interruption check.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O2 -DRAIL_SUPPORT_TILE=64 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/flight_census.cpp" -o build/t11-static/flight64
(
    cd build/t11-static
    ./flight64 ../../instrumentation/fast-reset/reopen-fine105.txt ../check-original.csv 284000 0 1
    ./flight64 ../../instrumentation/fast-reset/reopen-extra105.txt ../check-extra.csv 284000 0 1
    ./flight64 ../../instrumentation/fast-reset/reopen-fine105.txt ../check-270480-original.csv 270480 0 1
    ./flight64 ../../instrumentation/fast-reset/reopen-extra105.txt ../check-270480-extra.csv 270480 0 1
)
diff -u "$f/flight-270480-original.csv" build/check-270480-original.csv
diff -u "$f/flight-270480-extra.csv" build/check-270480-extra.csv
diff -u "$f/flight-original.csv" build/check-original.csv
diff -u "$f/flight-extra.csv" build/check-extra.csv
python3 -B "$f/flight_census_check.py" --prices 246806 271250 275000 284000 290000
g++ -std=c++17 -O2 -DRAIL_SUPPORT_TILE=16 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/flight_direct.cpp" -o build/t11-static/flight_direct
(
    cd build/t11-static
    ./flight64 ../../instrumentation/fast-reset/reopen-fine105.txt ../check-lower-original.csv 246806 0 1
    ./flight_direct ../../instrumentation/fast-reset/reopen-fine105.txt ../check-direct-original.csv 246806 512 37 53
)
diff -u "$f/flight-lower-original.csv" build/check-lower-original.csv
diff -u "$f/flight-direct-original.csv" build/check-direct-original.csv
python3 -B "$f/flight_census_check.py" --goal 246806 --only-original \
    --original "$f/flight-lower-original.csv" --direct-original "$f/flight-direct-original.csv"
g++ -std=c++17 -O2 -DRAIL_SUPPORT_TILE=64 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/flight_direct.cpp" -o build/t11-static/flight_direct64
g++ -std=c++17 -O2 -DRAIL_SUPPORT_TILE=16 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/flight_short.cpp" -o build/t11-static/flight_short16
(
    cd build/t11-static
    extra=../../instrumentation/fast-reset/reopen-extra105.txt
    ./flight_direct64 "$extra" ../check-direct-270480.csv 270480 0
    ./flight_direct64 "$extra" ../check-direct-246806.csv 246806 0
    ./flight_direct "$extra" ../check-direct-extra.csv 246806 512 \
        1300 1301 1302 1303 1308 1309 1310 1311 1312 1418 1464 1465 1529 1530 1531 1558 1560 1561
    ./flight_short16 "$extra" ../check-short.csv
    ./flight64 "$extra" ../part1.csv 246806 0 1 105 217
    ./flight64 "$extra" ../part2.csv 246806 0 1 1307 1686
    { cat ../part1.csv; tail -n +2 ../part2.csv; } > ../check-lower-partial.csv
)
for sample in direct-270480 direct-246806 direct-extra short lower-partial
do
    diff -u "$f/flight-$sample.csv" "build/check-$sample.csv"
done
python3 -B "$f/flight_census_check.py" --lower
```

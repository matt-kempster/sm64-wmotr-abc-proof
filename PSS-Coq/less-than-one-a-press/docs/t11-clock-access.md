# How close do the recorded controller routes come to the 1033 starts?

**None of the nine archived JP controller histories reaches any of the three sets of working starts.** Mario does reach rail 1033 in a grounded butt slide. The closest such sample to the latest 94 points is still 38.985 units away horizontally and 168.779 short on speed. He also needs to reverse his Z motion. Other controller histories remain open.

## The latest conditional finish

The [shifted program](../instrumentation/fast-reset/t11-clock-shift.cpp) begins at X 680.325562, Y −2348.819092, Z −5775.405762 and incoming speed **+268.840576171875**. Starting 23 binary32 Z steps below the top edge of the patch and changing the steering saves another 0.00299072265625 speed compared with the [corner program](t11-clock-arc.md).

Mario leaves 1033 at +269.776062 and reaches quarter 84 at X −4573.96484, Z −3251.00146. On the next movement he passes the diagonal at yaw −7392. The two air probes on each quarter and both body probes together cost 109.230956 in total wall correction. The first rebound occurs on 1417 at quarter 133. The gap above the floor goes from 498.713379 after movement 49 to 500.115234 after movement 50, allowing freefall on 51. The [trace](../instrumentation/fast-reset/t11-clock-shift.txt) reaches the early pickup test after movement 59 at Y −4408.20850.

The first successful speed is exact for the fixed inputs at the specified position, subject to the [same timing and movement conditions](t11-clock-arc.md). The scan starts at the [earlier quarter 84 lower bound](t11-clock-focus.md) and tests 908 consecutive binary32 speeds. Only the last reaches the final movement. At this speed 94 starting points work, each for all 4,096 final full-stick angles. This is a calculator result with archived camera angles through movement 58. These samples alone give no approach to the start of the flight.

## Comparing positions and motion together

The [comparison](../instrumentation/fast-reset/t11-clock-access.cpp) uses the nine inherited-A [controller replays from the PSS window](join1033.md#what-has-to-meet-on-the-rail), each paired with an A-up check. There are eleven observations of grounded butt slide on 1033 and four observations of airborne butt slide over 1511. For each program the calculation separately checks all 66,177 patch positions, keeps only the successful points and measures distance to the closest of them. The three sets may overlap and their steering instructions differ.

| Starting set | Grounded horizontal distance | Grounded 3D distance | Airborne 3D distance |
|---|---:|---:|---:|
| Entire 1033 patch, including failures | 38.954 | 39.892 | 15.897 |
| [173 points at +268.899719](t11-clock.md) | 38.981 | 39.919 | 15.954 |
| [16 points at +268.843567](t11-clock-arc.md) | 38.983 | 39.921 | 15.957 |
| 94 points at +268.840576 | 38.985 | 39.923 | 15.947 |

The [recorded comparison](../instrumentation/fast-reset/t11-clock-access.txt) picks the same two observations in every row.

- **Grounded, `launch` sample 555.** Mario reaches X 716.917114, Y −2340.217285, Z −5761.950195 at +100.061127 in butt slide. His facing is −23383, 9,520 yaw units or 52.30° from −13863. His X and Z velocities are −78.371 and −62.211. The 94-point program needs −261.082 and **+64.122**. Even the fastest grounded 1033 observation in this archive, `fly` sample 555, reaches only +100.152588. The [ordinary ground update bound](join1033.md#why-a-last-stick-change-cannot-repair-the-slow-arrival) explains why a single stick correction cannot supply that difference.
- **Airborne, `fly` sample 556.** Mario passes closer at X 678.621704, Y −2345.771484, Z −5790.965820 and +102.340919. He is already in airborne butt slide over floor 1511. The intended first grounded movement has to be available on 1033.

The three programs use stored slide yaw −14480 and a recorded ground camera yaw of +992 for their raw stick interpretation. The compared controller observations do not report both values. No camera match at a qualifying arrival has been established.

The [0.039-unit pass](../instrumentation/fast-reset/approach1494.md) measured the reference near X 919, Z −5600. The [30.195-unit miss](join1033.md) measured the older landing near X 691. The current patch is centered at X 680.341187, Z −5775.425781. The [1510 observations](timer-routes.md) refer to an earlier floor, where one run reached a fresh slide landing at +120.584633 and another had +313.283905 in eastward deceleration. They do not supply the motion on 1033.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) and the existing local `approach1494/verify.log` named by [the archive check](join1033.md#reproducing-the-checks). From the PSS proof directory in Ubuntu run

```bash
f=instrumentation/fast-reset
for n in t11-clock-shift t11-clock-access
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
    args=(../../instrumentation/fast-reset/t11-waiting.csv)
    if [ "$n" = t11-clock-access ]
    then
        args+=(../../../../../build/pss-tyler/approach1494/verify.log)
    fi
    (cd build/t11-static && "./$n" "${args[@]}") > "build/$n.txt"
    diff -u --strip-trailing-cr "$f/$n.txt" "build/$n.txt"
done
```

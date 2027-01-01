# Keeping enough speed at the pillar and still getting to the box

**The incoming speed can be as low as +268.1954345703125 in the static calculator.** This saves 0.051544189453125 over the [previous successful program](t11-window.md). The new finish needs some stick on the last movement. A second program works with the stick centered at +268.20782470703125.

Both start at the corner of the [1033 patch](t11-clock-cover.md), on the first uncapped grounded butt-slide update with inherited A. The raw controls use the archived camera for the ground update and air movements 1–58. The last input can be selected from just four cardinal directions for **any** camera yaw. The [ordinary airborne butt-slide arrival](t11-arrival.md) misses this patch throughout the tested +268 to +269 region. Other arrivals still need a controller history.

## What changed

The search varied pairs of early turns, then adjusted the turn after the pillar. The earlier approach to wall 770 was extremely sensitive to the first change. For example, one nearby attempt at +268.21 cleared the pillar and met wall 768 at X −5844.57 instead of continuing to 770. Moving the early part of the flight westward again and balancing later turns brought the freefall switch and pickup together.

The [verification program](../instrumentation/fast-reset/t11-clock-edge.cpp) freezes two of these turn sequences. Each uses the same ground stick (−118, −52), giving relative yaw +3157 with ground camera +992, stored slide yaw −14480 and facing −13863. Speed means the value **before** the grounded movement. Position and slide vector must match the same [row in the saved cover](../instrumentation/fast-reset/t11-clock-span.csv). The airborne clock starts fresh, with initial vertical speed zero and the first rebound available. See the [movement assumptions](t11-clock-cover.md#what-mario-has-to-bring).

| Event at the common corner | Edge program 0 | Edge program 1 |
|---|---:|---:|
| First incoming speed | +268.1954345703125 | +268.20782470703125 |
| Speed immediately after leaving 1033 | +269.110931 | +269.123291 |
| Speed on quarter 85, yaw −7376 | +263.330414 | +263.340851 |
| Clearance past Z −3201 on quarter 86 | 0.00048828125 | 0.02294921875 |
| Corrections at 1402 and 770, all probes | 99.095946 | 99.157228 |
| Rebound speed on 1417 at quarter 133 | +258.169067 | +258.184143 |
| Height above floor after movement 49 | 499.535156 | 499.534180 |
| Height above floor after movement 50 | 500.819336 | 500.820313 |
| Freefall begins | 51 over 778 | 51 over 778 |
| Distance from box center with neutral on 59 | 117.636255 | 116.939047 |
| Successful full-stick bins on 59 | 1,262 / 4,096 | 1,800 / 4,096 |

The [trace](../instrumentation/fast-reset/t11-clock-edge.txt) starts at X 680.3255615234375, Y −2348.819091796875, Z −5775.39453125. For program 0 a relative final turn of zero reaches X −6406.29297, Y −4402.91602, Z 5655.8291. The horizontal distance is about 116.14, inside the required radius of 117. The model checks the following Z ground pound through box and star interaction timing.

The speed scan begins at +259.89111328125, the [earlier bound for these starts](t11-corners.md). It checks every consecutive binary32 value through the first success, independently under relative turns and under raw sticks with the archived camera through movement 58. The first success comes at value 272,117 for program 0 and 272,523 for program 1, counting the initial speed as value one. Program 0 checks 150 more speeds for a total of 272,267 per interpretation. Both interpretations give the same first successes. Program 0 was also checked through +268.20001220703125 without finding a neutral success. The minima apply only to these particular programs at this one corner with these timing and passage requirements. This is a static calculation, with no new game replay or unrestricted minimum claim.

## Exact starting positions

The [position checker](../instrumentation/fast-reset/t11-clock-span.cpp) enumerates all 66,177 points at each named speed. It compares the relative and raw calculations through movement 58, requires the same state on success and checks every full-stick angle bin on 59. Identical states share that final calculation. The disjoint rectangles must expand to the computed set exactly. These two programs are numbered locally, independently of the earlier 85 programs.

- **Edge 0.** All 513 X values from 680.3255615234375 through 680.3568115234375 work at Z −5775.39453125. This single row is the whole successful footprint. The slide vector is (−260.455078125, +63.968254089355469). The row has 1,262 shared final angle bins and no neutral successes.
- **Edge 1.** 11,638 positions across 36 rectangles work with neutral on 59. These include the entire same X range at each of four Z values from −5775.41455078125 to −5775.4130859375. The slide vector is (−260.46710205078125, +63.971210479736328). The [full set](../instrumentation/fast-reset/t11-clock-span.txt) has 1,788 shared final angle bins.

Both use Y −2348.819091796875 throughout. The [stick table](../instrumentation/fast-reset/t11-clock-span-sticks.csv) gives one complete schedule per program, including an inclusive camera-yaw lookup on movement 59. It uses only bins that work **throughout** the corresponding footprint. For program 0 choose the following final stick.

| Camera yaw | Stick X | Stick Y |
|---|---:|---:|
| −32768 through −18215 | 0 | 127 |
| −18214 through −1831 | 127 | 0 |
| −1830 through 14553 | 0 | −127 |
| 14554 through 30937 | −127 | 0 |
| 30938 through 32767 | 0 | 127 |

The final camera is the only one varied here. Different camera histories before this point may need different controls. None of the [nine archived controller approaches](t11-clock-access.md) reaches even the larger search patch in a grounded butt slide.

## Reproduce

Use the [static calculator tables](rail-all.md#reproduce-the-result) and run from the PSS proof project in Ubuntu.

```bash
f=instrumentation/fast-reset
for n in t11-clock-edge t11-clock-span
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
    args=(../../instrumentation/fast-reset/t11-waiting.csv)
    if [ "$n" = t11-clock-span ]
    then
        args+=("../$n")
    fi
    (cd build/t11-static && "./$n" "${args[@]}") > "build/$n.txt"
    diff -u --strip-trailing-cr "$f/$n.txt" "build/$n.txt"
done
for n in t11-clock-span t11-clock-span-sticks
do
    diff -u --strip-trailing-cr "$f/$n.csv" "build/$n.csv"
done
```

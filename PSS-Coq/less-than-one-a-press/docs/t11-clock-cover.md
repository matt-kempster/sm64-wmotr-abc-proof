# A target on 1033 for the approach search

**The same steering plan works from 7,845 distinct positions at every one of 100 consecutive incoming speeds.** [Working backward](t11-arrival.md) rules out entry via a supported airborne butt slide or a flat rebound under the tested assumptions. [Other landing actions](t11-clock-link.md) remain open.

## Two target boxes

The [quarter 85 program](../instrumentation/fast-reset/t11_quarter85.cpp) numbered 1 reaches the early ground-pound pickup test throughout each of these two boxes. Bounds are inclusive, with every intervening binary32 value checked. Both use **Y = −2348.819091796875**. In this calculation Y is a single layer, with no vertical tolerance.

| Target | X | Z | Incoming speed | Positions × speeds |
|---|---|---|---|---:|
| Wider speed range | 680.3255615234375 to 680.3424072265625 | −5775.40625 to −5775.39892578125 | +268.246978759765625 to +268.25 | 4,432 × 100 |
| Wider ground area | 680.3255615234375 to 680.3568115234375 | −5775.42529296875 to −5775.39453125 | +268.249847412109375 to +268.25 | 32,832 × 6 |

The first box is the largest single X/Z rectangle common to all 100 speeds. There are 3,413 more common points outside that rectangle. The second box is the entire successful set at +268.25. One speed step below its six-speed interval, 35 positions fail. This is why checking just the corners or endpoints would be risky.

## What Mario has to bring

Start immediately **before** the first uncapped grounded butt-slide update. The [calculator](../instrumentation/fast-reset/t11_return.cpp) takes support from 1033 and checks the floor, both body probes and the ceiling. Across all 66,177 positions in the larger search patch the selected floor is 1033, and its rounded floor height agrees exactly with the indicated Y. The model requires this state at the ground update. It places no extra condition on which earlier floor Mario visited or whether he first arrived on 1033 by landing. A different current floor or an arrival already in the air needs its own calculation.

- The recorded program uses facing −13863 and stored slide yaw −14480. [Sixteen equivalent facings](t11-clock-link.md) can work, and a change to the first stick can compensate for a different stored angle. Slide velocity is the incoming speed times the game's sine and cosine of **facing**, rounded separately to binary32. At +268.25 it is (−260.508087158203125, +63.98126983642578125). Never combine a speed with another row's velocity.
- Use inherited A, with no new press. The ground stick (−118, −52) at camera +992 gives full magnitude and +3157 relative to stored slide yaw. The turn is applied in the same movement as takeoff. Mario gets three supported quarters and leaves on quarter four above the void floor 1653.
- The airborne calculation starts with zero vertical speed, its clock restarted and the first rebound available. The preceding ground action's timer is not an independent variable here. The [stick table](../instrumentation/fast-reset/t11-clock-cover-sticks.csv) gives both relative turns and the raw input interpretation of the archived camera through movement 58. The camera assumptions are sufficient for that raw sequence. A different camera requires verifying its inputs independently. The static calculation does not generate camera histories.
- Mario is still in front of the pillar on air quarter 85, passes behind the diagonal on 86 and rebounds on 1417 on quarter 133, movement 34 quarter one. The ordinary model allows 116 units of total wall correction and rejects corrections after the rebound. He spends 16 further movements in airborne butt slide, switches to freefall on 51 and takes a neutral stick on 59, which works independently of the final camera. The subsequent Z input is assessed by the early pickup clock in `hit`, including the horizontal distance below 117, headroom, box contact and the star's pickup window.

These are sufficient conditions for a specific continuation in the static model. Other programs, earlier actions and camera angles may have their own successful regions. This result supplies neither an unrestricted minimum speed nor an arrival from the PSS window.

## Exact masks for the calculator

Use X = 680.3411865234375 + i/16384 for i from −256 to 256, Z = −5775.42578125 + j/2048 for j from −64 to 64, and speed = 268.246978759765625 + slice/32768 for slice 0 through 99. The [100-speed cover](../instrumentation/fast-reset/t11-clock-sweep.csv) stores **2,449,027 successful combinations out of 6,617,700** in 702 disjoint rectangles, each tied to one speed. It uses the `q85-1` controls. Every point was checked with relative turns and independently with fixed sticks under the recorded camera angles. The two masks agree. The [check](../instrumentation/fast-reset/t11-clock-sweep.cpp) expands the rectangles and tests equality to the complete mask, rejecting duplicates. The [log](../instrumentation/fast-reset/t11-clock-sweep.txt) lists the full 21 rectangles common to all speeds.

To use the [six-profile cover](../instrumentation/fast-reset/t11-clock-cover.csv), match the profile, incoming state and a **single** rectangle in its own rows. The same profile key selects the steering schedule. The three quarter 84 programs require every final full-stick angle to pass, and a single raw full-stick example is listed for them. The three quarter 85 rows use neutral on movement 59.

| Profile | Incoming | Valid positions | Disjoint rectangles | Points in simple enclosing box |
|---|---:|---:|---:|---:|
| q84-first | +268.89971923828125 | 173 | 5 | 333 |
| q84-arc | +268.84356689453125 | 16 | 1 | 16 |
| q84-shift | +268.840576171875 | 94 | 2 | 102 |
| q85-0 | +268.40484619140625 | 2,052 | 1 | 2,052 |
| q85-1 | +268.246978759765625 | 7,845 | 21 | 11,925 |
| q85-1b | +268.25 | 32,832 | 1 | 32,832 |

The [archived access comparison](t11-clock-access.md) still matters. Of the eleven grounded observations on 1033 the closest to `q85-1b` is `launch` sample 555 at 38.954 horizontal and 39.892 spatial units away. Its speed is +100.061127, short by 168.188873, and its facing differs by 9,520 yaw units. The closest observation over 1511, `fly` sample 556, is only 15.928 spatial units away but is already airborne. The [comparison results](../instrumentation/fast-reset/t11-clock-cover.txt) concern nine paired replay histories. They do not rule out other routes.

## Reproduce

Use the [static calculator tables](rail-all.md#reproduce-the-result) and the [archived controller comparison](join1033.md#reproducing-the-checks). From the PSS proof directory in Ubuntu run

```bash
f=instrumentation/fast-reset
for n in t11-clock-cover t11-clock-sweep
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
    args=(../../instrumentation/fast-reset/t11-waiting.csv)
    if [ "$n" = t11-clock-cover ]
    then
        args+=(../../../../../build/pss-tyler/approach1494/verify.log)
    fi
    (cd build/t11-static && "./$n" "${args[@]}" "../$n") > "build/$n.txt"
    for ext in csv txt
    do
        diff -u --strip-trailing-cr "$f/$n.$ext" "build/$n.$ext"
    done
done
diff -u --strip-trailing-cr "$f/t11-clock-cover-sticks.csv" build/t11-clock-cover-sticks.csv
```

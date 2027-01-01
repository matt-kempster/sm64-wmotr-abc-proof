# Can the fast return use a different bounce after 1541?

**Moving the bounce along the finishing slope cannot rescue the observed approach within the ordinary one-bounce model.** Mario travels too far in positive Z before he can turn back toward the box. This holds even if the player could get the aligned butt slide the controller runs never got.

The [earlier test](aim-launch.md) needed a rebound on 1585 at Z −497.405, yaw −4384 and +259.493 speed. Here it can move anywhere on **1410, 1417 and 1585**. Timing, speed and facing can vary together. The [calculator](../instrumentation/fast-reset/aim1541-span.cpp) includes repeated static wall contacts on both sides of the bounce. This is an external calculation using existing Rocq bounds. There is no new game setup or emulator trial.

## Which starts are covered?

The [JP replays](aim-boxes.md) recorded **855 visits per A history, at 316 distinct positions**, all on 1541. They came from the charge on 982 and were decelerating, facing −4196. The nearest visit is 1/8192 unit in X from a working landing. That landing had a different heading after an earlier supplied rebound.

Grant the first group an immediate fresh butt slide. Extend the range to the entire rectangle X [1470,1477], Z [−2789,−2783] covering the 15 cells on 1541 and 1220. Require the selected support at Y in [−1943,−1942], speed [296.5,297.5] and velocity aligned to −4196. Both triangles have the same normal. The [first-slide enclosure](../instrumentation/fast-reset/aimstarts.cpp) grants all stick directions and magnitudes. Even allowing takeoff on ground quarter one, the two wall probes leave X in [1434,1456] and Z in [−2734,−2708]. Launch speed is in [272,304] and facing is within 512 of −4196. These intervals include every binary32 point meeting those conditions. **None of the 855 visits was on 1220.**

The other rows cover [143,051 earlier calculator projections](../instrumentation/fast-reset/aimstarts.md) granting a slide near 1584 and 1541, even where the action selector would reject it. Both start at Y in [−1945,−1938] and speed [303,305]. Their XZ bounds are [1442,1451] × [−2742,−2670] in the west and [2303,2304] × [−2732,−2731] in the east.

| Airborne departure | Facing range | Miss by at least |
| --- | ---: | ---: |
| Aligned first quarter over the 15 cells | −4708 to −3684 | 9.698 units too far along Z |
| Earlier west group, 138,024 projections | −4522 to −3937 | 244.241 units too far along Z |
| Earlier east group, 5,027 projections | +7900 to +8050 | 363.633 units short of westward travel |

The figures measure a failed inequality after allowing extra motion. The 9.698 figure is excess Z at the bounce, measured against a theoretical bound.

## How the exclusion works

Start airborne butt slide with zero vertical speed and the first bounce available. Require ordinary completed quarters, high positive speed, no change of action before freefall, no timer wrap, no additional lift and no change of heading outside air steering. Use the static course with no missing-floor fallback. Require a live floor at the freefall switch, followed by [BBMaths’s low immediate pickup](box-star.md).

1. **Heights.** Count quarters through impact as p, later whole movements through the Z position as n and whole movements before freefall as k. After 19 movements, total descent is 18.75p − 741. Allow 80 units of upward snap and half a unit of height error. An earlier bounce cannot reach this slope. Quarter 196 is already too low. After bouncing at +37.5, height gain is 39.5n − 2n². At n = 29 Mario is too low. Intersect with the low press Y in [−4424,−4370) and convert back to Z. The program checks rounded planes at every integer Z column.
2. **After the bounce.** Apply [RoryApproach.road_drop](../proofs/RoryApproach.v) and [NearFinish.room_geometry](../proofs/NearFinish.v) as in the [live-floor check](t11-lip.md). Freefall needs more than 500 units below Mario, impossible with k = 0 even allowing the first possible pushes below. The box also needs Z ≥5653. The [existing wall check](../instrumentation/fast-reset/back1585.cpp) bounds positive Z pushes at probe Y ≤−3500. Contract everything up to −1689, the interval [4060,4416] and the region beyond 5900. Repeated pushes cannot advance this contracted coordinate. For freefall, require only the smaller of the mandatory travel and travel to Z 4060. For pickup, grant all 356 units at the stairs. No correction limit in X is needed.
3. **Steering.** Cover rebound speeds with closed intervals of width 0.25. For each timing and interval, bound absolute rebound yaw from above using those later Z tests. Allow 513 yaw units per steering movement. Freefall fixes facing and adds sideways motion. The maximum forward projection plus ten times absolute sine decreases beyond 1024 yaw units at speeds above 135, checked by `directions()`. Near zero use the enlarged vector norm. The [Rocq steering rule](../proofs/RorySteering.v) gives a total turning limit of 256 times (launch speed + 1.16b − rebound speed) through rebound movement b. Reaching absolute yaw a before returning to at most L costs at least 2a minus the initial absolute yaw and L. Use that limit and the ordinary per-step bounds counted from both ends, with speed change −2.86 to +0.16. Reserve one coordinate unit on each segment for rounding and allow for the 16-unit lookup bins.
4. **Before the bounce, west.** For eleven movements, enclose both body probes and both air probes per quarter. No negative Z correction is possible in either west group. By then even the upper probe lies below −2000. At Z ≥−1500, the full wall scan shows that later probes preserve or increase the smaller of Z and 4000. The first possible adverse wall band starts at 5056. The calculation checks that the lower bound stays above −1498. Even at the closest timing, quarter 165 with 23 movements still to travel and 15 before freefall, this bound exceeds the largest permitted Z.
5. **Before the bounce, east.** If X travel is always nonnegative, Mario reaches X above 2580 in two movements. No wall pushes him back across that line. Otherwise some facing becomes negative. Starting at +7900 or higher, a visit to +16384 and then to a negative heading would cost more than the 47 available movements. Visiting the negative heading first costs even more. At the other extreme +7900 − 47 × 513 is above −16384. Hence raw Z travel is nonnegative. Until X reaches −4600, walls cannot take Z below −2775. In this region a push cannot help cross the 5,200-unit span from X 600 to −4600. Count every favorable westward increment and ignore eastward movement. Mario still falls short.

The [output](../instrumentation/fast-reset/aim1541-span.txt) gives 325 timing triples after initial height and coarse travel tests. Of those, 253 retain some speed after the optimistic post-bounce tests. Every one misses the approach test. A different heading, later takeoff, interrupted quarter, another landing, freefall above the death plane, a rebound beyond these triangles or another pickup timing remains open. The earlier successes facing about −23215 lie far outside the excluded headings.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) under Ubuntu. The optional argument verifies that the two projected groups enclose the [local comparison tables](../instrumentation/fast-reset/aimstarts.md#reproduce). Omit it to check the continuous enclosures without those files.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
  "$f/aim1541-span.cpp" -o build/t11-static/aim1541-span
(cd build/t11-static && ./aim1541-span ..) > build/aim1541-span.txt
diff --strip-trailing-cr -u "$f/aim1541-span.txt" build/aim1541-span.txt
```

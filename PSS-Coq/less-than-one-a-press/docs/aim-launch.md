# Where can the +259.493 rebound on 1585 come from?

**Follow-up.** [Earlier steering into 1541 and 1220](aim-boxes.md) confirms both finishes with JP inputs after a supplied rebound and checks all 855 projected visits from 982 in JP. The results below describe the original calculator search.

**There is a second way in.** Mario can begin the fresh butt slide on **1220** and leave in the first quarter, touching only wall **894**. In the calculator he reaches the same first rebound as the [JP pickup from a supplied 1601 start](../instrumentation/fast-reset/spent1541_jp.md). The old line starts on 1541, hits both 894 and 1050 and leaves in its second quarter. We still need a controller history that brings the right movement state to one of these launches.

The target after the bounce is X −6819, Y −4155.064453125, Z −497.40478515625, speed +259.492950439453125, facing −4384, vertical speed +37.5, first bounce spent, timer 40. The recorded continuation [reaches the pickup region](back1585.md). Merely reaching that floor at the right speed would not establish the continuation.

## What to aim for

Start a fresh grounded butt slide with speed **+291.264740**, facing **−23215**, horizontal velocity aligned with that facing. The recorded stored slide yaw is +32573. Use full stick at −3376 relative to the stored yaw. This yields velocity (−227.919678, −181.855438), **+291.579803** and facing **−23408**. The airborne inputs are full magnitude at +13344 relative to facing for 18 movements and +11760 for 22. Those are game-relative angles. A real controller history needs the appropriate camera and attainable stick values.

| Incoming X on 1220 | Incoming Z | Complete floor-query cells |
| --- | --- | ---: |
| [1470, 1471) | (−2788, −2783] | 5 |
| [1471, 1472) | (−2786, −2783] | 3 |
| [1472, 1473) | (−2784, −2783] | 1 |

Y must be the selected floor height at the truncated X and Z. For example, (1470, −1942.705078125, −2787.5) leaves at (1413.301636, −1942.705078125, −2760). The two wall probes both hit 894. The last wall on the flight brings X to −6819 and the landing sets Y. This explains how different launch positions can have the same ending.

The [dense sweep](../instrumentation/fast-reset/aimcorridor.md) accounts for **all 301,989,888 binary32 coordinate pairs** in those nine cells. A finer sample finds six additional cells on 1220 with at least one working point. On 1541 it finds 105 cells. The [examples](../instrumentation/fast-reset/aimwitness.csv) label the supplied points and the cells left unresolved. No new emulator run was made. The calculator matches X, Y, Z, speed, facing and floor on each of the 40 recorded air movements. Camera state, other stored fields and object timing are outside this comparison.

## Can the floor 982 return get there?

The [recorded launch comparison](../instrumentation/fast-reset/aimstarts.md) rejects 3,008 earlier controller launches for this particular first rebound. The six-bank projection from 982 misses the nine complete 1220 cells. But look slightly farther east on 1541. Of 33,042 projected visits to the rectangle X [1469, 1489), Z (−2789, −2783], **32,715 reproduce the exact rebound if we substitute the reference slide at the same XYZ**. Only 22 archived drops were cross-checked against JP, none of which establishes this launch.

[855 of those visits](../instrumentation/fast-reset/aimfast.csv) have at least +291.264740. They cover 316 distinct X/Z pairs. They are all in bank 0, at +296.733 to +297.133 and yaw −4196. For example, batch 350 row 35683 on sample 3689 gives (1476.829956, −1942.306030, −2783.998291) at +297.087128. Mario is facing 19,019 units away from the successful incoming −23215. The search grants him the ability to start sliding. The deceleration and slide-selection restrictions still matter.

**Even a free choice of stick on an immediate aligned slide is insufficient for these 855 visits.** The [interval test](../instrumentation/fast-reset/aimstarts.cpp) encloses the first quarter for speeds 296.5–297.5, velocity aligned to yaw −4196, any normalized side control and a loss factor in [0.9399, 1.00001]. Grant takeoff on that quarter at any speed from +272 to +304 and facing within 512 of −4196. The first 16 ordinary air movements must end at Z ≥ −136.336 if the facing and speed are to match at movement 40. Mario has passed Z −497.405 by over 361 units. All remaining allowed headings still move toward positive Z. Even allowing every compatible negative Z push from static walls at the remaining heights preserves Z ≥ −497.

This makes **changing the direction before the final slide** the useful next test. In particular, keep the 316 known position matches while looking for a different incoming velocity or a different preceding action. Merely tuning the airborne stick on the −4196 line cannot solve it. The bound is specific to the immediate first-quarter departure with aligned velocity and ordinary flight. The 855 rows supply neither a reachable slide nor a controller-only pickup.

## Working backward in stages

Here a **last support** is where Mario stands immediately before the ground quarter that goes over the edge. He might have landed on another triangle earlier in that same grounded movement. A contact quarter in these tables refers to the **rebound**, not the takeoff.

| Restrictions added in sequence | What the calculator still allows |
| --- | --- |
| Match the motion and position on 1585, let the timer vary | 178 of 465 static non-void supports, 19–49 movements |
| Also match timer 40 | 888, 889, 895, 1047, 1220, 1541, 1583, 1584 |
| Also match release speed +291.579803 and facing −23408, allow different air steering | 1220, 1541, 1583, 1584 |
| Also use the recorded ground vector and ordinary preceding body or ground checks | 1220 and 1541 |
| Also use the recorded air vectors | At most 163 queries on 1220 and 213 on 1541, all rebounding on quarter two |

These are outer bounds. A surviving query can cover a tiny fraction of a cell or be empty. With the recorded flight, all 8,713 positive half-unit starting samples from the wider grounded search have a last support inside that final cover. The 1/32-unit follow-up found clear first-quarter examples in 120 of the 376 cells. The remaining 256 cells have no example on that grid. This gives a concrete distinction between possible regions and actual examples.

* [Whole-course map](../instrumentation/fast-reset/aimlaunch.csv) groups by duration, rebound quarter and support. [Individual boxes](../instrumentation/fast-reset/aimlaunch-tiles.csv) preserve gaps between the 32-by-32 query tiles. There are 12,623 surviving tile and timing combinations, including 343 at timer 40. The boxes enclose positions before the last ground quarter. The grouped file also gives bounds on airborne X/Z and on speed irrespective of facing. Combining unrelated extrema can overstate what is possible.
* [Turn and speed calculation](../instrumentation/fast-reset/aimturn.md) couples the cost of turning to speed loss. At +291.579803 and 40 updates the required 19,024 yaw units leave only 76 units of slack in this upper bound. The [integer strips](../instrumentation/fast-reset/aimturn-strips.csv) allow new air inputs, with a separate marker for the recorded ground vector. Even with new steering the eight old 1220 boxes miss the necessary last-support range by at least 407 units along Z. These are different locations on the same triangle.
* [Fixed-flight cover](../instrumentation/fast-reset/aimfixed.csv) uses the last vector and the 40 recorded air vectors. It propagates intervals forward from each integer query and retries survivors as sixteen quarter-unit rectangles. We include possible wall pushes, drop, timer and earlier landing checks, relaxing floor tests on wide rectangles. The separate exclusion below covers all 17 remaining 1584 queries. X ranges in strip files are inclusive **integer indices**, with Z also an integer index.

### Why 1584 drops out on the recorded vector

1583 has no compatible drop on this vector. On 1584 the previous screen leaves 98 queries with integer X 1456–1462 and Z −2823…−2810. The [preceding wall test](../instrumentation/fast-reset/aim1584.cpp) works backward from each cell, then subdivides the possible wall inputs and applies the pushes forward. For the first quarter it checks the body probes at floor height. For a later quarter it checks the last upper probe of the previous grounded quarter. Reversing that previous quarter with the same vector and allowing 100 units of height change encloses the actual preceding static support within 20 units of the current height. This matters because a wall can stop pushing above its top.

For 91 queries neither wall check can produce that position. The final seven are at integer Z −2810. Across the enclosed height range the floor selector chooses 1220 once and 1541 six times. [All 98 results](../instrumentation/fast-reset/aim1584.csv) are recorded. A remote slide, a different ground vector, or a different way of entering the quarter is outside this exclusion.

## What Rocq establishes

[AimLaunch.v](../proofs/AimLaunch.v) checks both generated meshes, the local triangles and two contact heights, and checks the example 1220 takeoff's binary32 X, Y, Z and speed with both direction tables. The takeoff calculation assumes the incoming state and the local wall list. It does not prove that the controller can supply them. For an ordinary zero-lift flight giving +37.5 after the bounce, with the stated unsnapped height bound, Rocq proves 19–160 air movements. On the 1220/1541 height interval only 40–42 are possible. Movement 40 needs quarter two or later. Movement 42 needs quarter one.

The [calculator](../instrumentation/fast-reset/aimlaunch.cpp) supplies the tighter local height premise. The last Z step puts the preceding integer Z at −556. The local upper probe against 779 forces X at least −6819 or leaves Mario too far west to reach the target. The preceding floor height is −4149.48876953125. Mario was still airborne and can descend at most 18.75 in one quarter. We allow a lower unsnapped endpoint of −4168.241 in the calculator and −4168.25 in the proof. The spatial inverse, wall lists, timer filters and cell counts are calculator results.

The search grants arbitrary ordinary air inputs, positive high speed, no wind, no earlier bounce since launch, normal successful quarters and no additional action, facing or timer reset. It assumes a supported final ground quarter, static geometry and the standard binary32 movement model. It does not cover a different pickup rebound, an earlier interrupted movement or a new source of vertical speed. No global impossibility result follows.

The PSS audit passed the capstone and the new theorem, with all 164 modules connected. The capstone uses six allowed foundations and the new boundary uses four.

## Reproduce

Use the PSS project directory in Ubuntu-24.04 with the existing static mesh, JP trace and return banks described in [the controller comparison](../instrumentation/fast-reset/aimstarts.md). Run the [turn check](../instrumentation/fast-reset/aimturn.md) and [dense sweep](../instrumentation/fast-reset/aimcorridor.md) for the input tables and the nine-cell test. Then run

```sh
set -e
p=$PWD
d=$p/build
src=$p/instrumentation/fast-reset
for f in aimlaunch aim1584 aimfixed aimcorridor aimstarts982 aimstarts; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "$src/$f.cpp" -o "$d/$f"
done
(
  cd ../../../build/pss-tyler/corner-study
  trace=../direct1597-rom/aim.csv
  "$d/aimlaunch" "$d/aimlaunch-tiles.csv" >"$d/aimlaunch.csv"
  "$d/aim1584" "$d/aimturn-strips.csv" >"$d/aim1584.csv"
  "$d/aimfixed" "$trace" "$d/aimturn-strips.csv" >"$d/aimfixed.csv"
  "$d/aimcorridor" "$trace" "$d/aimcorridor.csv" check "$d/aimfixed.csv" "$d/aimwitness.csv"
  OMP_NUM_THREADS=5 "$d/aimstarts982" "$src" "$d/aimnear.csv" >"$d/aimstarts982.csv"
  "$d/aimcorridor" "$trace" returns "$d/aimnear.csv" "$d/aimnear-results.csv"
  "$d/aimstarts" "$d"
)
python3 -B "$src/aimcheck.py"
for f in aimlaunch aimlaunch-tiles aim1584 aimfixed aimcorridor aimwitness aimstarts982 aimfast; do
  cmp "$d/$f.csv" "$src/$f.csv"
done
```

In Ubuntu with the proof toolchain run

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.AimLaunch aim_launch_checked
```

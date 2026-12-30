# Can a different first bounce keep Mario steering?

**Yes, from supplied starts.** One line leaves 1597, bounces on 1591 and keeps the road within 500 units at every required check from 31 to 38. It then leaves 1175 at +329.543396 with a fresh timer. It points almost straight toward the negative Z boundary. There is no demonstrated controller entry or pickup here.

## Two groups of starts

[The forward search](latefirst.cpp) considers two distinct questions.

* Keep the 25 earlier 1601 and 1606 centers, grant their minimum delayed upward velocity and sweep upward in steps of 3 through +37.5, including that final endpoint. These are 138 supplied starts. Full relative stick changes once. The first direction is −8192 through +30720, the change is after update 3, 6, …, 30, and the second direction is −16384 through +30720. Direction spacing is 2048. Among 662,400 schedules, 55 passed the timer check on 31. Five hit a real floor on or after 31 and none did so at +288.390625 or faster. This is a sample over new headings, separate from the [987 exclusions](latepush.md) for a fixed destination.
* Supply grounded butt slide on each of [14 candidate floors](fresh14.md) with positive speed 291, 300, 310, 330, 350 or 376. Use `samples(t,2)`, facing 24576 through 43008 in steps of 256, slide velocity aligned to face and a forward ground input relative to stored slide yaw. Among 946,518 trials, 277,963 leave the ground. Hold a relative direction of 0, ±8192 or ±16384 in the air for up to 16 updates. This yields 10,814 first rebounds with at least 281 speed. We keep duplicates from different launches or inputs. The ordinary takeoff starts with zero vertical speed.

After each of those new first rebounds, try one direction from −16384 through +30720 followed by one from −16384 through +16384. Both have spacing 2048. Switch after update 10, 16, 22 or 28 counted from takeoff. This gives 17,648,448 schedules. In 11,403 the poll at 31 allows steering, 1,539 land on a real floor on or after that update, and [74 land at +288.390625 or faster](latefirst.csv). None has the earlier 1541 facing −23632 through −23201. The counts describe grid entries, including repeated movement histories.

| Starting floor → first rebound | Fast second landings | Fast immediate relaunches |
| --- | ---: | ---: |
| 1552 → 1258 | 1 | 0 |
| 1552 → 1259 | 20 | 10 |
| 1552 → 1262 | 34 | 5 |
| 1597 → 1591 | 19 | 8 |

## Why the fastest reset falls short

[Row 58](latefirst.csv) starts on 1597 at (5151.86084, −264.594452, 5336.13721) with +376 speed and facing +29696. The grounded slide leaves on quarter two above the death plane. On the first air movement a forward input rebounds on 1591 at +374.647736 and vertical speed +2. Use relative direction +16384 on updates 2–22 and −14336 on 23–38. These are ideal full sticks measured from the current facing. Both grounded inputs use relative angle zero from the stored slide yaw. No A press is requested.

The [trace](latefirsttrace.txt) records the two frame-start wall passes and then the poll, before each movement. Update 31 looks down at 1518 with 481.598 units of air underneath. The next polls see 1518, 1043, 1040, 1515, 1509, 1500 and 1501. None exceeds 500. On 38 Mario lands on 1175 with +329.379639 and facing +32431. The very next ground quarter launches him at +329.543396 and facing +32432. The code uses the PSS slide terrain and the default class on these triangles. For a grounded slide the game writes the velocity used for movement before capping the stored slide vector. The next air movement overwrites both slide components.

[The departure test](latefirsttrace.cpp) grants every direction bin and all normalized stick magnitudes in [0,1]. Its [interval version of the slide formula](latefirstbounds.h) uses 64 magnitude intervals per bin. All leave on quarter one with speed in [308.8025, 329.5436], unsigned facing 31919–32943 and Z between −6745.97 and −6740.78. Through the next five moves we grant ±513 yaw, −2.86 to +0.16 speed change per move and ±0.002 coordinate slack per quarter. Only the death plane 1653 lies underneath. Every branch still moving normally attempts Z at most −8199.098 by movement 5, quarter 4. A missing floor cancels horizontal travel. This calculation stops at that interruption and does not put Mario beyond the map.

## Which other landings can launch?

For each of the 74 high-speed contacts [check the actual body shifts](latefirstground.cpp) before the next grounded movement. Each test uses all 4,096 angle bins and normalized magnitudes 0, ¼, ½, ¾, 1. [Results](latefirstground.csv) include all 1,515,520 choices. Six contacts on 1175, eleven on 1176, four on 1177 and two on 1178 allow at least one fast relaunch each. Among the successful grid entries the smallest circular heading difference from the prepared T11 approach at −14216 is 16,413 yaw units. This comparison uses facing, not the direction of displacement after wall pushes.

For the other 51 exact landings an adaptive interval check covers **all** stick magnitudes on the first grounded update. It encloses quarter movement and concurrent wall hits with `refinedWall`, takes the union of all selected floor heights over the integer query cells, and tests the 100-unit separation before any ceiling rejection. Where this overestimate allows separation it subdivides direction and magnitude. All 51 fail to take off, including every one of the 15 landings on 1507. This leaves other approaches to the same floors open.

## What changes when we steer again at 31?

[Refinement](latefirstrefine.cpp) takes the first rebound of each high-speed row. It tries moving the earlier steering change by up to four updates, the first post-bounce direction by up to 3,072 units in steps of 128 and the second by up to 4,096 in steps of 1,024. It removes repeated combinations for a given start. For each of 41,154 prefixes still able to steer on 31, it tries 64 directions for the rest of the flight. Of 2,633,856 branches, 250,587 land at +288.390625 or more. The [results by floor](latefirstrefine.txt) include 104,282 branches with at least one equally fast relaunch among five relative directions (0, ±8192, ±16384). “Fast” means meeting this screening threshold. It gives no guarantee of enough speed for a specific finish.

**Changing the landing on 1507 works locally.** Of 36,793 fast arrivals there, 126 can leave immediately. These are new contacts outside the initial 15. The example based on row 42 of the coarse table starts on 1552 at +310, bounces on 1262 at update 7, checks floor 1047 with 328.040 clearance on 31 and lands at X 1683.30408, Z −6267.90967 on 39. Wall 973 on the first grounded quarter helps send him off. At +292.298035 and yaw +31070 he is heading farther east. All 199,680 sampled continuations of this landing were interrupted before a new landing or timer change.

**The strongest westward lead is farther along the outside rail.** From row 56's supplied 1597 start, a first bounce on 1591 leads to floor 1170 at update 42. The next slide leaves on quarter two at X −677.559204, Y −2454.92383, Z −6662.62695, speed +313.440765 and yaw −20846. That facing differs by 6,630 from the prepared T11 heading. This is a comparison of directions at different places. He has already gone west and north of T11. Across 327,680 fresh schedules, 4,359 stay in flight through update 30 and switch to freefall on 31. Even the largest Z among those transfers is −4214.672. The box is still far away.

[Both lines](latefirstfollow.txt) were replayed in the [static calculator](latefirstfollow.cpp) from their supplied ground poses. On the next reset, try 64 full ground directions, then 32 full air directions, one change after 5, 10, 15, 20 or 25 movements and 32 final directions. The continuation test stops at a transfer, second landing, non-ordinary collision, low ceiling or missing floor, or after 31 movements. It does not simulate the rest of a freefall. The refined 1507 result shows why the exact no-launch results above should stay attached to their individual landing positions.

## Scope and reproduction

This is a static calculator with ideal relative directions and inherited A. No camera, fixed raw-stick history, dynamic objects, supplied-pose access, or box pickup is established. In particular, the +376 example supplies **positive** aligned slide velocity on 1597. The familiar high negative speed on 982 does not establish this pose. The 14-floor search grants fresh high-speed slides and has no global completeness claim. The geometric tests use the ordinary slide formulas from `mario_actions_moving.c`, air steering and bounce dispatch in `mario_actions_airborne.c`, frame geometry checks in `mario.c` and quarter-step order in `mario_step.c`.

From the PSS proof directory in Ubuntu-24.04, use the [existing first-contact data](late1541.md#reproduction). Keep assertions enabled and run the checked-in calculators on the original static table.

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
for bin in latefirst latefirsttrace latefirstground latefirstrefine latefirstfollow
do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "$src/$bin.cpp" -o "$p/build/$bin"
done
cd ../../../build/pss-tyler/corner-study
"$p/build/latefirst" "$src" "$p/build/spent1541check.log" > "$p/build/latefirst.out"
for bin in latefirstground latefirstrefine
do
  "$p/build/$bin" "$p/build/latefirst.out" > "$p/build/$bin.out"
done
for bin in latefirsttrace latefirstfollow
do
  "$p/build/$bin" > "$p/build/$bin.out"
done
for bin in latefirst latefirstground
do
  cmp "$p/build/$bin.out" "$src/$bin.csv"
done
for bin in latefirsttrace latefirstrefine latefirstfollow
do
  cmp "$p/build/$bin.out" "$src/$bin.txt"
done
```

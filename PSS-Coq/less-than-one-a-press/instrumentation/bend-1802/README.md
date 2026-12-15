# Changing the bend before wall 1008

**No controller connection found from floor 982.** The requested finish works from a prepared start. The ordinary grounded approach to that start fails locally, regardless of which earlier bend supplies the speed. The last seven ground quarters would have to include a 105.522-unit drop from rail 888. Mario leaves the ground there. The check depends on movement and collision assumptions. There is no global impossibility result.

nim found T11. Kieran made the T11 and high-speed reference recordings. All experiments here use the JP movement implementation or the separately identified static model. None adds a Rocq result.

## What works from X = 1802

On floor 1518 the [earlier example](../pre-1186-890/README.md#where-the-fast-return-runs-out-of-distance) at X = 1802, Z = −4154.47509765625 has Y **−2114.06298828125**. The copied Y of −2114.735595703125 was 0.672607421875 below this deck. Replaying at the actual floor height preserves the pickup at all five previously shifted points.

| Updates after the prepared start | Event | Signed speed | Yaw |
| ---: | --- | ---: | ---: |
| 0 | Decelerating at X = 1802 | +324.211304 | −19922 |
| 2 | Turn on 1044 | −322.211304 | −11646 |
| 4 | X = 2050.531982, Z = −4663.193359 | −320.211304 | −11646 |
| 5 | 1186 | +319.211304 | −20470 |
| 8 | 1041 | −316.211304 | −7554 |
| 11 | 1189 | +313.211304 | −14096 |
| 15 | 903 then 1034 at nim’s T11, freefall | +309.211304 | −14096 |

At fixed speed +324.2113037109375 and yaw −19922, [angles.cpp](angles.cpp) found 888,832 binary32 Z positions on 1518 at X = 1802 in the static floor query. The scheduled turns and airborne pair worked at **891 consecutive values** from −4154.8251953125 to −4154.390625. [JP replays](reverse.py) confirm the pickup on every one of those 891 and misses immediately outside on both sides. The prepared history uses A held before the window warp. From the pair, Mario lands on 1033 at +2, breaks the box at +61, sees the box’s child star at +70 and uses that same star in action 0x1904 at +173.

Only **nine** of those 891 starts, from −4154.4775390625 to −4154.4736328125, give exact members of the [890 positions before 1186](../skip-1008/README.md#a-nearby-finish-that-really-comes-off-1186). The other 882 wins show why a search for the star should also accept trajectories outside the old intermediate set.

## What prevents a grounded arrival

The [reverse check](reverse.py) uses rounded binary32 quarter movements. Working backward from the example gives these positions. Two Z alternatives arise from rounding across the change of float spacing.

| Quarters earlier | X | Z, one alternative | Surface |
| ---: | ---: | ---: | ---: |
| 0 | 1802 | −4154.475098 | 1518 |
| 1 | 1877.711548 | −4127.646973 | 1518 |
| 4 | 2104.846191 | −4047.162354 | 1518 |
| 6 | 2256.947266 | −3993.265381 | 1583 |
| 7 | 2332.990234 | −3966.319580 | 888 |

One full update earlier, either Z = −4047.162353515625 or −4047.162109375 at X = 2104.84619140625, Y = −2098.930908203125, +325.211304 and yaw −19922 reaches the exact example and collects when prepared. Another three quarters backward put Mario on top of rail 888. Forward, the drop from −1986.313843 to −2091.835449 exceeds the 100-unit ground limit in `perform_ground_quarter_step` in `src/game/mario_step.c`. Deceleration switches to freefall. All 891 successful Z values have the same obstruction.

There are 1,782 possible rail points across the strip. In a separate JP check, each point was put at the **start** of a movement with one extra unit of speed so the first quarter after deceleration matched the required mid-update quarter. All 1,782 had no push, found floor 1583 below, retained rail height and entered freefall on that first quarter. This isolates the drop. It supplies the rail point and does not establish access to it. There is also no eighth unpushed ground predecessor in the selected floors.

The conditional exclusion assumes seven completed quarters in first-person ground deceleration with unit losses, ordinary static floor movement, floor normal Y in [0.97, 1], and no additional displacement or heading change independent of a wall. It screens the last possible wall correction at each reversed point, including simultaneous hits and corrections before movement. The wall queries use radii 24 and 50, test Y in [−2090, −2010] or [−1970, −1900], at most one hit per triangle per query, one unit of tolerance on projected coordinates and summed rounding per axis, and 0.1 on plane distance. The remaining candidate wall 1183 cannot leave the required X at either radius. See the script for the floor and query restrictions. Other actions, landings, skipped quarters, other surface layers, offsets or displacements can fall outside this argument.

## What the controller actually achieved

[verify.py](verify.py) starts from the window warp and ordinary PSS spawn, with the castle approach prepared. Each replay uses the [floor 982 charge](../east-charge/README.md) through sample 3584. The script specifies the changed inputs relative to [quick](../early-east/inputs.csv) or [fast42](../into-1042/inputs.csv). Samples count completed movie inputs. A up and A inherited give matching action, XYZ, velocity, speed, facing, floor and logged walls on 1,078 controller samples across eight runs. No new A press occurs.

| Run | Sample | X | Z | Signed speed | Yaw | Route detail |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| via1135 | 3664 | −825.249 | −5262.680 | +324.211304 | 13648 | 1135 then 1008/1007 |
| via1136 | 3666 | −582.035 | −5916.496 | +324.211304 | 21564 | 1136 → 1009 → 1200, avoids 1008 |
| via1139 | 3665 | −4028.996 | −4324.138 | +324.211304 | −2394 | 1139, repeated rail turns, avoids 1008 |
| tight | 3681 | 1788.114 | −4153.678 | −308.486664 | 24912 | 1135, 1008/1007, then toward 1184 and 1186 |
| east | 3710 | 1947.716 | −4162.817 | +277.529938 | −14831 | 1211 → 1057 → 1008 |
| inner | 3713 | 1968.776 | −4164.023 | +273.092468 | −12149 | 1129 → 1210 → 1056 → 1007, avoids 1008 and 1009 |
| outer | 3751 | 1854.148 | −4157.805 | −235.169250 | −22928 | 1130 → 1140 → 1009, avoids 1008 |
| short | 3780 | 1811.329 | −4155.009 | +206.761810 | −16796 | Both velocity components negative, 9.345 units away |

The first three runs reach the exact speed more than 2,800 horizontal units away. The faster nearby run, **tight**, misses by 13.909 units and 15.725 in speed magnitude. Its speed has the opposite sign. It moves toward decreasing X and increasing Z at (−210.994, +225.045). The required motion decreases both.

At each of the last five [actual positions](arrivals.txt), replacing only speed or only facing fails. Replacing **both** once, keeping the actual XYZ, floor, action and camera, gives the scheduled turns and a pickup with inherited A. Four enter the exact 890. Outer wins outside that set. The same continuations with A up miss the box. They use [camera-adjusted sticks](finish.csv) for 58 updates and the [upper finish](../incoming-1189/finishes.csv) from 59 onward. The [observations](observations.csv) mark every assisted branch separately. On the substitution row the velocity vector still records the preceding move. The next update recomputes it. For tight, short and inner, rounding alone rules out even one complete preceding ground update at those exact coordinates under the reverse assumptions.

**Reversing the speed sign matters after T11.** Giving tight −324.211304 and yaw +12846 reproduces the same positions through the pair at −309.211304. The landing has −303.354736 instead of +306.502075, and the same sticks miss the box. This leaves other finishes untested.

## Speed, direction and travel tests

The [static results](angles.txt) test all 65,536 facings at each of the last five actual speeds. The model finds zero paired contacts within 24 movements or before leaving deceleration. At tight with yaw −19922 and positive speed the scheduled launch works at 1,317 of 541,110 binary32 magnitudes from 308.4866638183594 through 325. The ranges are 324.203704834–324.203735352 and 324.203826904–324.243927002, rounded for display. JP confirms pickups at all four endpoints, misses at the two intervening floats and at both outside neighbors. These are fixed-position results.

The [rear sweep](bends.cpp) varies every binary32 X from −7536 to −5178, at Y = −4587, Z = 6475 and yaw zero. The first movement speed is −(324.2113037109375 + n) for n from 45 through 58. Stop on a turn on the first movement or an exit from the model. Of 67,608,590 hypothetical starts, 11,997,076 survive to the target magnitude. [The counts](bends.csv) include 5,200,814 positive arrivals, 812,693 without a 1008 push. None has the requested positive speed and yaw together. The nearest positive one is 2,580.449 units away. The nearest positive one avoiding 1008 is 2,877.188 away. These are static trials, with no guarantee the starting states are reachable.

The [travel check](budget.py) requires the specified road sections in increasing X order, a loss of at least one unit of speed per update and no horizontal displacement beyond the speed allowance. From dash at sample 3652 the old **+20.541** margin grants free direction at the endpoint and uses favorable rail edges. Reserving just the last unpushed quarter makes the route **122.440 short**. Even varying the grade and allowing one unit of coordinate error leaves about 119.728 missing. Reserving the last full move costs 561.867 more than available. Requiring just one of the seven upper cuts on the deck instead of the rail edge costs 12.229 to 47.802 more than available even with free final direction.

## A grounded alternative through 1185

On the prepared upper history one update before 1185, fix X = 2098.158447265625, Y = −2084.350341796875, speed **−326.211304** and yaw **−12194**. Of 8,192 tested Z values, 18 from −3930.559814453125 + k/4096 for k = −11 through 6 turn on 1185, reach one of nine positions at **X = 1921.78564453125** two moves before 1044, then enter eight members of the 890 and collect with inherited A. These 18 are the exact-set successes. Other Z values may win outside that set.

The fast dash branch at 1135 on sample 3637 is already **74.052** units short of the pre-1185 strip under the travel assumptions. All eight new controller bends also fall short. [The first-turn scan](first.cpp) records [maximum X by wall and speed](first.csv) across the flat rear sweep. Grant free direction from each bend, count only X travel to the first crossing at −2003 and use a lower bound of 5427.801 from there. The minimum deficits across those bends are 70.014 on 1135, 71.570 on 1136 and 382.149 on 1139. This limits the 18 specified inputs under the stated crossings and speed losses.

**[Follow-up on airborne transitions](../air-1044/README.md).** Neutral freefall overshoots 1044. An assisted delayed dive reaches the correct yaw but loses speed. Even a prepared landing with matching position, signed speed and facing loses the required motion to sliding. Requiring one of the original 890 positions still discards most of the working X = 1802 finishes.

## Reproduction

Use the [guide variables](../../docs/guide.md) and [surface dump](../late-1042/search/README.md) from the workspace root. Keep movies, game data and binaries local.

```powershell
$study = "$pss/instrumentation/bend-1802"
& $python -B "$study/verify.py" $movie --limits
& $python -B "$study/reverse.py" $movie
& $python -B "$study/budget.py" $movie
```

For the static checks, use Ubuntu-24.04 from the workspace root.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bend-1802
out=build/pss-tyler/corner-study
for prog in bends first angles; do
  g++ -std=c++17 -O3 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include "$study/$prog.cpp" -o "$out/check-$prog"
done
(cd "$out" && export OMP_NUM_THREADS=5 && ./check-bends > bend-out.csv && ./check-first > first-out.csv)
(cd "$out" && ./check-angles < "../../../$study/arrivals.txt" > angles-out.txt)
diff --strip-trailing-cr "$study/bends.csv" "$out/bend-out.csv"
diff --strip-trailing-cr "$study/first.csv" "$out/first-out.csv"
diff --strip-trailing-cr "$study/angles.txt" "$out/angles-out.txt"
```

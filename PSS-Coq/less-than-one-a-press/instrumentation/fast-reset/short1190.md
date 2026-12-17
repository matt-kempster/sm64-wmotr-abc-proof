# Earlier controller turns on 1190 and 1189

**The first positive turn on 1190 comes in 62 movements at +299.783844.** It saves 12 movements over the [prepared pickup location](lip-turns.md#a-second-position-with-a-verified-pickup) but faces too far toward increasing Z. On the same route, two more turns on 1042 bring the heading closer. They cost six updates each including their return trips. The controller-only pickup remains open.

**[What saving 25 movements buys](window1190.md#would-saving-25-movements-solve-it).** This walk would have 312.783844 magnitude after 49 movements. A separate fast sidestep actually has +328.783966 then, and a prepared continuation at that speed works after moving the start along 1190.

## Save a walk before entering the chute

The [JP replay](short1190.py) starts at the ordinary window warp after the usual prepared castle approach. It uses Kieran’s opening, the floor 982 charge, and controller inputs throughout PSS. nim identified T11. Both inherited A and A up give the same road measurements on the non-kick routes here. The replay checks position, signed speed, facing, action and ordered wall IDs after the mouth. Neither history adds an A press.

For the `near` route follow [fast44](../air-1044/starts.py) through sample 3606. Request turns of −8192 relative to current facing for 18 walks through 3624, using C-left on 3612. Each walk can only turn partway. The script selects a raw stick using the actual camera for each request and prints the inputs. Then use (−88, −122), (−47, −127), C-up with (−10, −107), (0, −120), then center. The last two walks before C-up make the desired −1884 facing available one poll earlier than on the [previous walk](earlier-kick.md).

| Sample | Movement | Event | X | Z | Speed | Facing |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 3628 | 1 | Mouth | −6770.509 | 3795.975 | −360.783844 | −1884 |
| 3689 | 62 | 1190 | 1757.244 | −6042.870 | +299.783844 | −6902 |
| 3695 | 68 | 1189 | 1937.875 | −5736.877 | +293.783844 | −10344 |
| 3701 | 74 | 1190 | 1827.652 | −5923.598 | +287.783844 | −13786 |

The sign-changing walls are 1139 → 1061 → 1209 → 1055 → 1014 → 1200 → **1190** → 1042 → **1189** → 1042 → **1190**. Each of the last two round trips changes facing by −3442. The first 1190 exit would need a further −5882 yaw units to match −12784. The second trip overshoots by 1002 units. At movement 74 the new route is 1.100311 faster and 2.162 XZ units from the old location. The comparison speed +328.3994140625 is still 40.615570 higher. That value works at X 1826.552490, Z −5925.459473 with the supplied facing. The cost of a pickup at the new walk’s exact 3701 position remains open.

## Earlier ways of reaching the same walls

These are separate JP replays. For backward motion add 32768 to facing and wrap to signed 16 bits to obtain the travel heading. The count includes the movement onto the chute and the turn itself. Among the backward departures, `release` and `back89` have the largest magnitudes on their respective walls. `short89` reaches 1189 earliest.

| Replay | Movement | Wall | X | Z | Speed | Facing |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| short89 | 60 | 1189 | 1911.097 | −5782.238 | −302.883850 | +28599 |
| release | 61 | 1190 | 1662.978 | −6202.561 | −308.985321 | +20476 |
| kick | 63 | 1190 | 1733.140 | −6083.703 | +292.718353 | −6990 |
| early89 | 63 | 1189 | 1916.943 | −5772.336 | +287.783783 | −6883 |
| outer | 65 | 1190 | 1804.232 | −5963.272 | +295.169250 | −6630 |
| back89 | 67 | 1189 | 2026.606 | −5586.563 | −307.536926 | +29392 |
| kickNear | 69 | 1190 | 1825.617 | −5927.044 | +286.718292 | −5708 |
| kickAim | 71 | 1190 | 1846.300 | −5892.006 | +280.424286 | −10726 |
| fast89 | 76 | 1189 | 1864.301 | −5861.513 | +300.314941 | −5792 |

The [two-poll earlier release](../bypass-1192/charge-downhill.md) gets a travel heading of −12292 on 1190, just 492 units from the comparison. Its XZ position differs by 321.779 units and the speed sign is different. At positive speed, the first 1190 inside a 100-unit XZ radius is `outer`. The [lip kick](lip-early.md) gives a closer XZ match, 1.840 away on `kickNear`, with a 7076-unit facing error. With A up all three B + C-up kick attempts gave moving punch on 3624 and stopped by 3641.

## Scope and reproduction

The [static screen](short1190.cpp) combines 171,431 prior rows with 16,755 generated here. Batches can overlap. It advances earlier starts for up to 12 ground updates to reach Z ≤ 4067 and retains the 141,183 rows with −6869 ≤ X ≤ −5845, Y > −4600 and 3600 ≤ Z ≤ 4067. This row counts as movement one. Fixed JP replays count the first matching deceleration update from entry. The static model assumes continuous first-person deceleration, checks through movement 116 while incoming magnitude is at least 255, and stops at unsupported ground transitions. A turn means the final quarter triggers a sign change. A westward departure has negative X velocity.

The fastest positive departures screened were +299.783844 on 1190 and +300.314941 on 1189. No positive departure on either wall before movement 74 came within both 100 XZ units and 1024 yaw units of the comparison. Of the 918 earlier positive 1190 exits inside that radius, the smallest heading error was 2058 on `kickAim`. The static screen found no 903 → 1034 or 1038 pair in one upper movement query. These are finite results. The radius and yaw window are search choices. Neither is a necessary condition for pickup.

Using the [guide variables](../../docs/guide.md), replay the fixed controls with the first invocation. The second generates the four new input tables. The searches change the 3606 prefix, camera timing, number of walks, penultimate turns and raw C-up stick.

```powershell
$study = "$pss/instrumentation/fast-reset/short1190.py"
& $python -B $study $movie
& $python -B $study $movie build/pss-tyler/short1190
```

For the full screen use the [older batches](../bypass-1192/late-branches.md), [positive returns](../bypass-1192/positive-join.md), [fork](fork-kick.md), [1194](into-1194.md), [1181](access1181.md), [lip](lip-early.md), [fast reset](fast-join.md) and [surface dump](../late-1042/search/README.md). Running with only the last four paths checks just this search. In Ubuntu-24.04 from the workspace root run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include \
    "$study/short1190.cpp" -o build/pss-tyler/short1190/screen
cd build/pss-tyler/corner-study
../short1190/screen ../air1044/starts ../angled-downhill/gen.starts ../angled-downhill/all.starts \
    ../charge-downhill/combined ../downhill/triple ../downhill/walk \
    ../before1190/variants ../late-branches/short ../positive-join/kicks \
    ../positive-join/varied ../fork-kick/direct ../fork-kick/kick \
    ../into-1194/new ../into-1194/delay ../into-1194/exact \
    ../access1181/fresh ../lip-early/starts ../lip-early/fine \
    ../fast-join/starts ../fast-join/tune ../short1190/new \
    ../short1190/fine ../short1190/cam ../short1190/zoom
```

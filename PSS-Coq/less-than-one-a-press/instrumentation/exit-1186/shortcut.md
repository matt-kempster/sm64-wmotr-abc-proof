# Can Mario skip 1183 and join just before 1044?

**No controller connection in this search.** There are 33 controller arrivals where supplying speed and yaw once leads to the box star with inherited A. All 33 lie in three small regions. Approaching those regions on the ground with that motion would require a drop greater than the 100-unit ground limit. The reverse check covers ordinary uninterrupted deceleration in the static model. Airborne arrivals, changes of action, different speeds or headings and other positions remain open.

nim identified T11. Kieran made the reference recordings. These tests use the JP [floor 982 route](../east-charge/README.md) with the prepared castle approach, normal slide spawn and the inherited-A and A-up histories kept separate. No new A press is used.

## What the controller reaches

The [static search](shortcut.cpp) starts from the [40,854 controller samples](../air-1044/starts.py) with inherited A. It follows ordinary deceleration to the first departure from the ground model or sample 3795. In the rectangle X = 1450 to 1800 and Z = −4270 to −4225 there are **3,759 observations from 3,438 starts**. The rectangle includes both the [1630 approach](../before-1190/README.md#bypassing-the-obstruction) and the prepared eight-turn approach at X = 1620.225. These are sample extrema. The [JP replays](shortcut.py) check the displayed controller observations with both A histories.

| Observation | Start, sample | X, Z | Signed speed | Yaw |
| --- | --- | --- | ---: | ---: |
| Closest to the 1630 point at magnitude at least 323.696167 | 25563, 3665 | −244.035, −5636.530 | −325.783966 | −2582 |
| Highest magnitude inside the rectangle | 2151, 3681 | 1588.352, −4267.212 | +309.213715 | −4196 |
| Fastest of 252 positive-speed visits with X and Z both decreasing | 11278, 3735 | 1722.259, −4233.135 | +251.072205 | −17079 |
| Fastest positive-speed visit among the 33 assisted joins | 25663, 3691 | 1740.313, −4253.750 | +294.283997 | +11610 |

The first point is still **2224.663 horizontal units** from start 1630's target. Start 2151 has increasing Z. To test whether changing direction alone could help, take each of the 92 rectangle observations with speed magnitude at least 306. Allow every 16-bit yaw at the original speed. Of 6,029,312 cases, 1,825,944 turn immediately on 1044 or coplanar 1049. Follow those turns for up to 20 updates including the first turn, allowing arbitrary intervening contacts until exit from the ground model. **None makes the 903/1034 pair in a quarter's upper wall query.** This comparison grants a heading change the controller might never achieve.

## What works with assistance

From the rectangle test the first turn on 1044 or 1049 at +1 update, 1186 at +4, 1041 at +7, 1189 at +10 and the airborne 903/1034 pair at +14 with X ≥ 919. The static screen has zero successes with unchanged motion, speed alone changed to +323.6961669921875 or yaw alone changed to −19971. Supplying both gives 33 successes. In JP the unchanged and single-field comparisons on those same 33 miss the pair during those 14 updates for both A histories.

For all 33, JP confirms the assisted turns and launch, landing on 1033 at +16, breaking the box at +75, identifying the child by parent at +84 and using that child in the pickup action at +187 with A inherited. For example, start 25663 follows `quick` with (−63, 75) at 3602 and C-up (−119, 44) at 3607. Its assisted branch picks up the star at 3878. Each replay with A up, the same supplied motion and the same steering still lands on 1033 but misses the scheduled break and pickup.

## Why the motion fails on the ground

The [reverse calculation](prior1630.py) encloses the 33 positions with three rectangles. At yaw −19971 it covers the entire interval +323.6961669921875 through +323.835052490234375, shifting the [nearby 3695 interval](../before-1190/README.md) by nine updates. Only the lower endpoint was used in the forward pickup tests.

| JP cases | X interval | Z interval | Quarters back to rail | Required drop, at least |
| ---: | --- | --- | ---: | --- |
| 6 | 1487.030 to 1487.044 | −4239.431 to −4239.213 | 11 | 105.5532 from 888 to 1583 |
| 22 | 1739.71 to 1740.32 | −4254.00 to −4253.70 | 8 | 105.4261 from 888 to 1621 |
| 5 | 1759.56 to 1761.69 | −4255.21 to −4254.96 | 7 | 106.1297 from 1181 to 1517 or 1518 |

Assume the [local static floor and wall conditions](../before-1190/reverse.py), four completed ground quarters per update, unit magnitude losses, no independent steering or extra displacement, and a target at the end of the update before the next pre-movement queries. At each reversed point test the last possible wall query with hits, including simultaneous contacts and both radii. For an upper hit include possible displacements by the preceding lower query. All candidates fail the preceding floor or required height check. Without another correction the earlier floor is too high for a grounded step down. The calculation is outside Rocq.

A useful next target is **a different action before the rail crossing**, or a different join near X = 1620 where the known earlier turn on 1183 feeds the working motion. Applying the drop result to the full width of the slide would incorrectly exclude that earlier turn.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace root. The default JP run checks three controller observations and five assisted examples. The full run also needs the local starts and the static output.

```powershell
$study = "$pss/instrumentation/exit-1186"
$out = "build/pss-tyler/cut1044"
New-Item -ItemType Directory -Force $out
& $python -B "$study/prior1630.py"
& $python -B "$study/shortcut.py" $movie
& $python -B "$study/../air-1044/starts.py" $movie "$out/starts"
```

In Ubuntu-24.04 use the existing [local surface dump](../late-1042/search/README.md).

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/exit-1186
out=build/pss-tyler/cut1044
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$study/shortcut.cpp" -o "$out/shortcut"
cd build/pss-tyler/corner-study
../cut1044/shortcut < ../cut1044/starts > ../cut1044/shortcut.out
```

Back in PowerShell at the workspace root, verify all 33 assisted and unassisted comparisons.

```powershell
& $python -B "$study/shortcut.py" $movie --scan "$out/starts" "$out/shortcut.out"
```

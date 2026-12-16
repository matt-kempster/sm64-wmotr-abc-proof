# Moving the westward turn downhill

**The fast 1192 → 1038 → 1190 return moved about one tenth of a unit downhill. It still passes 312 units uphill of nim’s T11.** Changing the final turn to 1191 gets much closer in position. That approach carries only 151 units of westward velocity at the relevant quarter-step. The direct floor 1510 launch needs more than 300 westward. No tested controller route here produced the paired push or a box-star pickup.

nim identified T11. Kieran made the reference movies. The JP replays start from the project’s prepared castle approach, use the ordinary PSS window entry and charge on 982. The primary history holds A before the warp and continuously afterward. The separate A-up replays agree on the measurements below. Neither history presses A inside PSS.

## Comparing the approaches

Use X = 993 and Z = −5614 as the reference corner. Increasing Z is downhill here. Interpolating between push-free positions measures where a path runs. Collision detection samples the individual quarter-steps.

| Approach | Last westward turn | Signed speed on the crossing update | Yaw | Interpolated Z at X = 993 |
| --- | --- | ---: | ---: | ---: |
| [Start 40](../near-charge/approach.md) | 1190 | −305.942719 | 20476 | −5926.345694 |
| Walking stick (−36, −105) | 1190 | −305.956482 | 20476 | −5926.249853 |
| Walking stick (−40, −119) | 1190 | −305.956482 | 20476 | −5926.248524 |
| [Release the charge two updates earlier](charge-downhill.md) | 1190 | −305.982819 | 20476 | **−5926.245335** |
| [Angled approach through 1192 and 1038](angled-downhill.md) | 1191 | −277.004700 | 26760 | −5601.443379 |
| [Different line through 1194, skipping 1192](angled-downhill.md) | 1190 after 1037 | +272.753723 | −12112 | −5614.016366 |

**Where Mario actually turns.** Start 40 leaves 1190 on 3679 at (1662.931519, −6202.638184) in X/Z. The earlier release leaves on 3677 at (1662.979858, −6202.557129). That moves the turn **0.081055 downhill** and the crossing **0.100359 downhill**. Both leave the wall facing 20476. The earlier release carries −308.982819 at the turn and loses three more speed units by the crossing.

The last two runs fall on their second quarter. Via 1191, Mario moves from (1002.164, −5615.529) in X/Z to (965.022, −5558.438) at Y = −2367.996. On the 1194 line he moves from (995.665, −5615.173) to (934.147, −5588.467) at Y = −2368.881. Both second endpoints are east of X = 919. The latter touches only 903 on the next centered update.

## Why a one-unit change reroutes Mario

Use the [via1136 inputs](../bend-1802/verify.py) starting at 3585. Set (67, 28) at 3603, one of the walking sticks below at 3610, C-up with (62, −78) at 3612 and (0, −120) at 3613. Center afterward. Both variants leave 1192 at −315.956482 and yaw 31702 on 3672.

| Stick at 3610 | X leaving 1192 | Signed distance to 1037 on quarter four of 3676 | Next two turns |
| --- | ---: | ---: | --- |
| (−36, −105) | 1006.287415 | −24.000488 | 1038 at 3676 → 1190 at 3679 |
| (−35, −105) | 1006.294006 | −23.997559 | 1037 at 3677 → 1188 at 3681 |

The lower wall check has radius 24. The first line passes just outside 1037, hits 1038 low and high and reverses immediately. The second line gets **both 1037 and 1038 on the lower check**. It ends the update without an upper push or a reversal. Reading only the last wall ID would report 1038 on both lines and miss the change. [The JP check](downhill.py) reads the two push heights and computes the binary32 plane distance from the earlier position.

## What still has to change

[The Rocq result](limit-downhill.md#what-rocq-now-establishes) gives an exact X-only threshold at yaw 20476. Even starting as far west as X = 993 on 1510 requires backward speed magnitude **325.551056**. The earlier charge release is already 19.568 short on the crossing update. The angle on the 1191 line cannot reach X ≤ 919 even at magnitude 512.

Changing the angle alone at the measured turn also leaves a displacement problem. For a direct floor 1510 probe at horizontal magnitude ≤ 323 the theorem requires VX < −300, VZ < 120 and starting Z > −5640. From the turn, allow any nonnegative multiple of that final velocity plus an extra displacement (u,v). This includes earlier motion in another direction, all pushes and rounding. The extra displacement must satisfy **v + 0.4u > −5640 − Z − 0.4(X − 993)** using the turn coordinates.

| Observed turn | X | Z | Required extra v + 0.4u |
| --- | ---: | ---: | ---: |
| 1190 at 3679, walking stick (−40, −119) | 1662.978394 | −6202.559082 | > 294.5677 |
| 1190 at 3677, earlier charge release | 1662.979858 | −6202.557129 | > 294.5651 |
| 1191 at 3705, angled return | 1452.228882 | −6360.755371 | > 537.0638 |

The [separate prepared tests](limit-downhill.md) shift the incoming heading and position one update before 1192 at unchanged speed. Moving the crossing 39.296 downhill that way costs westward velocity. The projection bounds leave other trajectories open. A useful next test is a **late change of direction after 1190 or 1191**. First travel downhill on a steeper line, then turn west just before the launch. Look for the change while the horizontal speed still exceeds 306, and score the actual quarter-step, paired push and pickup. The [longer tested turns via 1042](angled-downhill.md#turning-farther-west-after-1192) do change the heading but leave under 269 speed.

## Scope of the search

The [generator](downhill.py) uses inherited A. In the grid, 3603 ranges over X = 60…127, Y = 15…69. A speed filter of 382.53…382.63 leaves 503 sticks, reduced to 76 representatives by velocity and speed. Test 3610 at (−64…−36 by twos, −105) and six C-up sticks. In the second batch, fix 3603 to (67, 28) and C-up to (62, −78), then try all 65,536 raw stick pairs at 3610. Both batches select the specified walking state with X between −6930 and −6720 at 3612, keep the first position/speed/yaw representative and require yaw-zero deceleration on 3613. The batches can overlap. These filters can discard other useful states.

The [static screen](downhill.cpp) runs up to 115 further updates, stopping at a model exit or when the next update would start at speed magnitude ≤ 278. It counts push-free westbound crossings of X = 993 with increasing Z following turns on 1192 → 1038 → 1190. An additional supplied grid starts at Y = −4587, Z = 6475 and yaw zero, with integer X from −6912 to −5749 and first movement speed magnitude from 365 to 383.54 in steps of 0.02. The grid grants these states independently of controller access.

| Batch | Starts | Crossings | Best Z | 903 → 1034 upper pairs |
| --- | ---: | ---: | ---: | ---: |
| Three changed sticks | 4,882 | 1,226 | −5926.249853 | 0 |
| All walking sticks at 3610, after selection | 284 | 137 | −5926.248524 | 0 |
| Supplied rear grid | 1,080,192 | 3,538 | −5926.251731 | 0 |

Only the selected examples were followed in JP under both A histories. The walking comparisons run through sample 3730. Model counts are finite observations. No global exclusion of 1192 or the box star follows.

## Reproduction

Use the [guide variables](../../docs/guide.md) and [local surface dump](../late-1042/search/README.md). In PowerShell run

```powershell
$study = "$pss/instrumentation/bypass-1192"
$out = "build/pss-tyler/downhill"
New-Item -ItemType Directory -Force $out
& $python -B "$study/downhill.py" $movie
& $python -B "$study/downhill.py" $movie --grid "$out/triple"
& $python -B "$study/downhill.py" $movie --walk "$out/walk"
```

From the workspace root in Ubuntu-24.04 run

```bash
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/downhill.cpp" -o build/pss-tyler/downhill/downhill
cd build/pss-tyler/corner-study
../downhill/downhill < ../downhill/triple
../downhill/downhill < ../downhill/walk
../downhill/downhill --rear
```

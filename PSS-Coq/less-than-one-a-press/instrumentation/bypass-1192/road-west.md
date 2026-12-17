# A westward turn on the road side of 1177

**Controller inputs get Mario onto floor 1507 only 0.0108 units from a working 1189 departure.** From that controller position a JP pickup still needs **15.135101 more speed** and a **45.27°** turn. A second controller position needs **15.060822 more speed** and **45.44°**. An earlier change in facing can preserve enough speed but gives another wrong direction. The complete controller route remains open.

nim found T11. Kieran made the reference recordings. The [JP checks](road-west.py) use the prepared castle approach, ordinary window entry, floor 982 and the [controller templates](../air-1044/starts.py). They run with A inherited and separately with A up throughout. There is no fresh A press. Sample numbers mark completed updates.

## Two controller positions that support a pickup

For each template follow the ordinary inputs from 3585, change the two sticks shown, then center after 3608. Both turn on 1189 at 3690. The values on the left below come entirely from controller inputs. The assisted tests replace **only forward speed and face yaw** at that point. They leave XYZ, action, floor, camera and slide state intact.

| Row and template | Earlier stick | 3607 C-up stick | Controller X, Z | Controller speed, yaw | Assisted speed, yaw | T11 speed |
| --- | --- | --- | --- | --- | --- | ---: |
| 6249 `via1135` | 3602 (−117, 34) | (8, −29) | 1889.306641, −5819.151855 | +297.557129, −5792 | +312.692230, −14033 | +308.692230 |
| 7649 `tight` | 3603 (−75, 38) | (27, −66) | 1890.231934, −5817.584961 | +297.835175, −5792 | +312.895996, −14064 | +308.895996 |

Both assisted replays get 903 → 1034 on 3694, land on 1033 on 3696 and use 58 sticks then Z on 3753. With inherited A the box reacts at 3755, spawns a child star at 3764 and Mario uses that child in action 0x1904 on 3867. Both A-up trials land and leave the box intact through 3867.

On 6249, changing speed alone at 3690 still runs toward 1045. Changing only facing runs into 1038 and 1034. Neither gives the pair by 3694. For yaw −14033 and inherited A, **59 consecutive binary32 speeds** from +312.692230224609375 through +312.694000244140625 give an airborne pair on 3694, out of all 330 values from +312.68994140625 through +312.699981689453125. Both successful endpoints were tested through pickup. +312.691986 from the nearby prepared start misses here.

### Why the same finish inputs can fail

The angle used for the first butt slide depends on `slideYaw`. At landing the [alternate 1042](../alternate-1042/README.md) template `first` has −7206, 6249 has −32180 and 7649 has −30720. On the first slide update the game uses the intended direction relative to that stored angle. For 6249 at the lower successful speed the following inherited-A tests differ on the third stick after T11.

| Sticks | Third stick | Intended yaw | Relative to slide yaw | Forward speed | Box |
| --- | --- | ---: | ---: | ---: | --- |
| Old `first` finish | (64, 89) | 4564 | −28792 | +289.388153 | Intact |
| New finish aiming for the old intended yaw of 3702 | (94, 112) | 3703 | −29653 | +289.264435 | Intact |
| New finish aiming for the old relative yaw of 10908 | (11, −98) | −21269 | 10911 | +304.160858 | Pickup |

The last two tests have identical inputs except for the third stick. For a different approach, check the stored slide angle as well as the camera before reusing a tail.

## Can the approach be shortened?

The ordinary 6249 route turns on 1200 at 3662, 1018 at 3665 and 1199 at 3668. The long path through 1026 → 1196 → 1031 → 1184 → 1034 → 1189 uses 22 more updates. At 1199 Mario has +319.557129 but X = −1242.379. He can afford only six more full updates of one-unit deceleration while keeping at least 312.692230. Even traveling exactly east with no wall displacement, six such updates give less than 1900 units against a gap of 3131.685.

The [static screen](road-west.cpp) tries **each of 65,536 supplied facings** at each completed sample from 3652 through 3674 of that route. Keep the actual speed, allow ordinary turns, and follow through the first drop, unsupported step or last update with magnitude at least 306. Among 1,507,328 trials, 74,381 positive westward turns on 1189/1190 also go downhill, including 19,093 with at least +312.692230. No trial gives either T11 pair.

The closest of those fast turns is also verified in JP. At 3654, before 1204, change only yaw from +9468 to −6858 at (−1510.151, −4324.123) and −333.557129 speed. Mario turns on 1194 at 3664, 1038 at 3668 and 1189 at **3671**. That saves 19 updates. The result is X = 1889.022583, Z = −5819.633301, **+316.557129** and yaw **−6962**, 0.559 units from the 6249 exit. The next turn is on 1041 at 3674. The [follow-up](shortcut1194.md) reproduces these headings through a slower controller route. It also explains why changing only the approach to 1194 fails to supply the low-speed finish under the stated bounds. Changing the last 1034 contact on ordinary 6249 is already too late at −301.557129.

## How low can the straight return go?

The local refinement starts with [`first`](../alternate-1042/README.md) at 3697. Instead of the controller X = 1516.198364, speed −289.095276 and yaw −17248, supply **X = 1515.711181640625, speed −314.691986083984375 and yaw −7617**. The controller Z = −5382.0830078125 works. Z = −5382.08447265625 also works and gives the positions below. Of the 16 subsets of these four changes, only those two combinations give either pair through 3703.

| Sample | Result | X, Z | Speed |
| ---: | --- | --- | ---: |
| 3699 | 1190 and 1189 pushes, turn on 1189 onto 1507 | 1889.301147, −5819.161133 | +312.691986 |
| 3702 | On 1510 after three updates without wall pushes | 993.000305, −5614.999512 | +309.691986 |
| 3703 | First quarter 903 → 1034, airborne | 920.896118, −5598.840820 | **+308.691986** |

Both preparations use the earlier `first` finish unchanged, land on 1033 on 3705 and collect the correct child at 3876 with inherited A. Both land but miss the box with A up.

The [binary32 reverse calculation](road-west-limit.py) puts the bottom of the **specified straight crossing** within 0.002015 of this example. It excludes launch speeds from +305.95 up to, but excluding, **+308.689971923828125**. The first surviving value passes necessary tests only. This is a conditional Python result outside Rocq.

* Start a full update after the turn, at signed plane distance 50 ± 0.002 from the common plane of 1189/1190. Use fixed positive speed direction, unit decay per update, quarter movement on 1506–1511 and no intervening displacements. Round speed times sine or cosine, grade times the quarter velocity, and position addition to binary32 separately.
* The last quarter starts on 1510 or 1511 with X ≥ 993 and Z ≤ −5614. Require the raw query X in [916,919] and Z in [−5600.44,−5597], as in the [direct check](../direct-1042/refined.md). The screen does not require the final wall heights, corrected position or landing. Alternative queries, wall corrections and other actions remain open.
* Test all 4096 JP sine bins across the speed range through +308.692. The final quarter leaves 56 possible directions. Projecting the reverse travel onto the rail normal eliminates at most 11 and at least 14 quarters. For 12 and 13 quarters invert rounded motion on each axis, allowing every floor supported by the truncated coordinates and merging surviving ranges. Bisect the speed range in binary32 steps of 1/32768. Only 13 quarters at yaw −14048 through −14033 survive anywhere in this range.

## Search scope and reproduction

The ten overlapping [return batches](positive-join.md#search-scope-and-reproduction) contain 112,728 rows. Use the [static deceleration model](../late-1042/search/README.md) from each start, centering through 3770, stopping at a drop, unsupported step or magnitude ≤255 before the next update. Count a pair on consecutive 903 and 1034 or 1038 contacts in one upper movement query. None occurred. For westward, downhill turns, meaning velocity X < 0 and Z > 0, the highest positive exits were +300.313873 on 1189 and +298.883850 on 1190. All turns of magnitude at least 306 had negative speed, either yaw +29392 on 1189 (142) or +20476 on 1190 (6763). The sample maxima were reproduced in JP with both A histories.

* For the earlier negative approach, take speed ≤−310, X in [990,2180), Z in [−6200,−4780], excluding 1177. Deduplicate by XYZ, speed and yaw. From 22,319 states try −9200 to −6640 in steps of 16 and each value plus 15. Keep the first ordinary turn if on 1189/1190. Follow up to ten updates while starting magnitude exceeds 306, stopping at another turn, drop or unsupported step. In 7,186,718 trials there were 3,322,374 such turns and no subsequent pair. Among the original returns the closest negative state fast enough for `first` at 3697 was still 515.119 away.
* At the 14,075 positive westward and downhill exits, look for a four-update route. Near the target direction, try seven facing bins and locally adjust speed to approach X = 993 after three updates. The code filters by direction and distance and tries a local grid at 1/2048 spacing. Of 532,276 supplied trials, 1609 produced an airborne pair with corrected X ≥ 919. The smallest speed increase sampled was 15.060822 on 7649. These are search results, with repeated states possible. Only the explicit JP replays establish pickup.

Use the [guide variables](../../docs/guide.md) from the workspace root and the same surfaces file as the direct check.

```powershell
$study = "$pss/instrumentation/bypass-1192"
& $python -B "$study/road-west.py" $movie
& $python -B "$study/road-west-limit.py" build/pss-tyler/corner-study/surfaces
```

For the optional static search, generate the eight original batches and both kick batches as in [positive-join](positive-join.md#search-scope-and-reproduction), then in Ubuntu-24.04 run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
mkdir -p build/pss-tyler/road-west
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/road-west.cpp" -o build/pss-tyler/road-west/road-west
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=4 ../road-west/road-west ../air1044/starts ../angled-downhill/gen.starts \
    ../angled-downhill/all.starts ../charge-downhill/combined ../downhill/triple \
    ../downhill/walk ../before1190/variants ../late-branches/short \
    ../positive-join/kicks ../positive-join/varied > ../road-west/road-west.out
```

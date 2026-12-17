# How much cheaper can the direct 1042 turn get?

**A prepared JP pickup works at +329.102447509765625.** This saves 0.0047607421875 from the [previous replay](README.md). For the uninterrupted road crossing defined below, a separate Python interval check excludes positive launch speeds from 306 through 329.098 inclusive. That leaves less than 0.004448 between the check and the replay. The check is conditional and has no Rocq certificate.

**[The neighboring 1038 triangle](../fast-reset/window1190.md#a-prepared-49-movement-finish-via-1042)** allows an assisted +325.783966 launch via 1042 and 1190. The interval below uses the 1034 edge and distance band. Its bound applies only under the stated conditions.

The main obstacle is still the approach to 1042. The unassisted `angle` controller route at sample 3698 has +289.823303 at yaw −10199 and a different position. This example supplies 46.279144 more speed as well as changing position and facing. For a substantial speed saving, look for a different crossing, such as an intervening collision or a change of action. The [slower pickups prepared after 1042](../alternate-1042/README.md) illustrate how changing direction during the first leg can help.

nim identified T11. Kieran developed the reference recordings.

## JP replay

The [verifier](verify_refined.py) follows the existing controller approach, then sets position, speed and yaw once at sample 3698. Seven neutral stick updates take Mario through both turns. The previous [finish](finish.csv) works unchanged. The table reports the supplied start and the game results.

| Sample | Event | X | Z | Speed | Yaw |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3698 | Prepared, Y = −2281.940673828125 | 1576.026123046875 | −5506.251953125 | +336.102448 | −9790 |
| 3699 | 1042 | 1311.263916 | −5312.526855 | −335.102448 | −8418 |
| 3702 | 1190 then 1189 three times | 1847.941040 | −5889.227539 | +332.102448 | −13232 |
| 3705 | 903 and 1034, fourth quarter | 919.000488 | −5600.255859 | +329.102448 | −13232 |

Both A histories reach the same launch and land on 1033 two updates later. With A inherited across the warp the target box reacts at +60, spawns its child at +69 and Mario uses that exact child at +172. With A up throughout, the same inputs leave the box intact through +172. Neither branch presses A during play.

The [local search](refine.cpp) varies the earlier preparation by −256 through +256 binary32 steps of X and 0 through 400 steps down in speed, holding the other fields fixed. Its static landing filter accepts 23,799 of 205,713 combinations. The cheapest candidate on this grid used −163 steps of X and −156 steps of speed. The final twelve quarter-step grades in that simulation come from 1507 three times, 1508 twice, 1506 three times, 1509 once, 1510 twice and 1511 once.

At Y + 60 = −2310.431640625 the lower edge of 1034 puts the real-arithmetic limit on query X near 916.76842. The JP query is (916.768310546875, −5598.94189453125) before either push. It clears the corrected X threshold by only 0.00048828125.

## Scope of the interval check

[interval_screen.py](interval_screen.py) uses the 4,096 sine-table directions from JP Wafel and the local road and wall dump. It checks the following model for positive T11 speed `s`.

- The 1189 departure has signed plane distance 50 ± 0.002. Start at the beginning of an update and take any positive number of quarters on triangles 1506 through 1511. Keep one direction, lose one speed unit per update, and have no intervening displacement beyond the allowances below. Each quarter travels its starting triangle's Y normal times that update's speed divided by four.
- The final quarter starts on 1510 or 1511 with X ≥ 993 and Z ≤ −5614. Truncate X and Z toward zero for the floor tests. Require the pre-push query to have X in [916, 919] and Z in [−5600.44, −5597]. Require the 903 and 1034 distance bands, the lower edge of 1034 at Y + 60, and X ≥ 919 after the paired correction. These are necessary tests for the specified model. The screen omits other triangle edges and does not simulate the landing.
- Allow horizontal travel errors per quarter of 1/4096 in X and 1/2048 in Z. Allow 0.001 each for floor height, wall distance, the lower-edge X comparison and the final corrected X. These are assumptions of the screen. The screen does not verify the floating-point implementation.
- Use the lateral inequalities of the [direct-turn analysis](../../docs/transport-1042.md) when they help the exclusion. In the direction tangent to 1189, the first leg's unit projection is at most the second leg's projection plus 0.003. The first leg's travel length is at least 2.91 times `s` from three updates at grade ≥ 0.97. From the 1042 departure to the query the decrease of the tangent coordinate is at most 502, with a further 10 units allowed for corrections. If the second projection is `t < −0.003` and the second travel length is at least `r`, the necessary inequality is `(t + 0.003) × 2.91 × s + t × r ≥ −512`. This test is relevant to the 13-quarter approach. It need not apply if Mario changes direction between 1042 and 1189.

The code uses integer interval endpoints at scale 2⁴⁸ and rounds bounds outward. The last quarter's necessary X and Z travel leaves 177 directions. Normal travel from 1189 falls short for at most 11 quarters and overshoots for at least 14. For 12 and 13, the code subdivides the continuous box of query X, query Z and speed. It walks backward, retaining a range of grades from all triangles that might contain each earlier quarter's start. This allows more floor choices than a real trajectory. It rejects an interval only if a necessary condition fails throughout it. The 12-quarter case closes without the lateral inequality. The 13-quarter case also uses it. The script checks that the new JP observation lies outside the excluded interval and survives the geometry tests.

The check does not address other floors, obstructions that redirect Mario, different movement actions, other T11 queries, or the general controller-only question. The earlier [Rocq result](../../proofs/Direct1042.v) has its own assumptions and remains unchanged.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) and the same local [surfaces file](../late-1042/search/README.md) as the earlier search.

```powershell
& $python -B "$pss/instrumentation/direct-1042/verify_refined.py" $movie
& $python -B "$pss/instrumentation/direct-1042/interval_screen.py" build/pss-tyler/corner-study/surfaces
```

For the optional finite search, run in Ubuntu-24.04 from the workspace root.

```bash
pss=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
dir=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$pss/instrumentation/direct-1042/refine.cpp" -o "$dir/refine1042"
cd "$dir"
./refine1042
```

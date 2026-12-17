# Earlier freefall onto floor 1033

**A longer fall can reach 1033 above 309 speed. The three verified longer falls all arrive going the wrong way.** Each required supplied starting motion. No tested controller route landed on 1033 from these starts or collected the box star. nim identified T11 and Kieran made the reference recordings.

## What the controller can do

The [JP checks](early-1033.py) use the ordinary PSS entry from the project's prepared castle approach and the floor 982 charge. For each [angled return](../bypass-1192/angled-downhill.md) below, try every raw X,Y stick pair from −128 through +127 on the **first poll after the drop**, without any new button. Run with inherited A, then separately with A up from entry.

| Route | Drop sample | X, Y, Z after drop | Forward speed | Yaw |
| --- | ---: | --- | ---: | ---: |
| short | 3714 | 934.147, −2368.881, −5588.467 | +272.754 | −12112 |
| east | 3710 | 965.022, −2367.996, −5558.438 | −277.005 | +26760 |

All **262,144** comparisons end that poll still in freefall over 1653. The test checks the end of one update. It leaves earlier changes, new non-A buttons and later landings open.

The [static search](early-1033.cpp) starts with the [eight overlapping batches and two kick batches](../bypass-1192/positive-join.md#search-scope-and-reproduction). Follow first-person deceleration through sample 3795, the first drop, an unsupported step or starting magnitude below 240. Of 112,728 rows, 51,542 had a first drop. Retain 50,940 at Y ≥ −2437, including 5,426 at magnitude ≥300. For the first three air updates use center or one of eight full relative directions spaced every 8192 yaw units. Choose independently from the same nine for the rest of the flight. Stop at landing, unsupported floor, upper wall knockback, Y below −2437 or 30 air updates.

None of **4,126,140** trajectories sampled 1033 as the floor on an air quarter, landed on 1023, 1028, 1032 or 1036, or produced consecutive pushes from 903 then 1034 or 1038 in one air wall query. The closest modeled air quarter to the upper vertex (919, −2267, −5544) was 118.28 units away on the east route. Among flights still at magnitude ≥300 on their closest quarter, the best was **2932.02** away. The model simplifies air motion, skips ceilings and ledges and uses ideal stick directions. These are finite screening results.

## What happens with supplied starts

Keep the action, camera and timing from the [36145 fork](../bypass-1192/positive-join.md) at 3674. Supply position, floor, floor height, forward speed and facing once. Center through landing. The JP results hold with both A histories. The air count excludes the drop update and includes the landing update. VX and VZ are the velocity fields at landing, before the next movement.

| Floor | Supplied X, Z | Speed, yaw | Air updates | Speed on 1033 | VX, VZ on 1033 |
| ---: | --- | --- | ---: | ---: | --- |
| 1173 | 672.750, −6784.667 | +316, +2109 | 4 | +309.600 | +61.797, +303.370 |
| 1174 | 654.792, −6858.208 | +316, +2040 | 4 | +309.600 | +59.934, +303.743 |
| 1268 | 1458, +4334 | +371, −32512 | 29 | +330.850 | −8.119, −330.750 |
| 1510 | 999.208, −5619.875 | +346, −13783 | 1 | +343.650 | −333.094, +84.522 |

1173 and 1174 arrive moving east. Both leave 1033 immediately toward increasing Z. The longer 1268 line lands with a push from 900 and hits 1193 five updates later. The 1510 comparison uses the familiar 903 → 1034 contact, then 1038 → 1034 → 1034 on landing. That one has the desired westward component. It leaves at +337.926 in a neutral butt slide through the air. For all four landings, test 80 centered updates and, separately, the first 80 inputs after landing from the 36145 finish. The box never entered break action 3. Reaching 1510 with that heading and speed still needs a controller route.

The supplied static grid illustrates the tradeoff. On 1175–1178, **400,779** of 945,450 trials sampled 1033 at least once in flight and zero landed there. On 1173 and 1174, 21,736 trials landed at magnitude ≥306, but even across all speeds the smallest nominal X components (speed times sine of yaw, before stick correction) were +48.95 and +38.04. From the upper road that component reached only −37.66. Of the local road trials, all 16 landings began on 1510 and used the 903 → 1034 pair. A promising next test is an approach that can deliver westward speed on 1510 before the drop.

## Reproduction

Use the [guide variables](../../docs/guide.md) and the local input batches linked above. Omit `--axes` for a nine-stick smoke test.

```powershell
& $python -B "$pss/instrumentation/fast-reset/early-1033.py" $movie --axes
```

In Ubuntu-24.04 from the workspace root, use the existing local `corner-study/surfaces` dump.

```bash
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/early-1033
mkdir -p "$out"
flags=(-std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include)
g++ "${flags[@]}" "$study/early-1033.cpp" -o "$out/controller"
g++ "${flags[@]}" -DEARLY_PREPARED "$study/early-1033.cpp" -o "$out/grid"
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=2 ../early-1033/controller ../air1044/starts ../angled-downhill/gen.starts \
    ../angled-downhill/all.starts ../charge-downhill/combined ../downhill/triple \
    ../downhill/walk ../before1190/variants ../late-branches/short \
    ../positive-join/kicks ../positive-join/varied > ../early-1033/controller.log
../early-1033/grid > ../early-1033/grid.log
```

The grid requires a drop during the first deceleration update. It uses up to 48 air updates. Group 1 starts at X = 1458 on the upper road. Other groups use triangle samples with barycentric denominator 24, aimed toward 1033 with small angular offsets. The source gives all step sizes and directions. Grid summaries list group, trials, drops, trajectories sampling 1033, landings, landings at magnitude ≥306, highest landing magnitude and minimum nominal VX. Grid log rows for magnitude ≥300 give group, relative sticks (−8192 means neutral), air count, quarter, second paired wall or zero, then X, Y, Z, signed speed, yaw and floor at start, drop and landing.

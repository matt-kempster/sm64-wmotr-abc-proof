# Another westward turn after 1190 or 1191

**The fast lines ran out of time for another turn.** At speed magnitude 306 or more, none of the subsequent sampled ground quarters touched a wall or entered freefall. Slower lines do turn west again. One reaches X = 928.904 before a push from 1038, still 9.904 east of the required X ≤ 919. No controller launch was found.

nim identified T11 and Kieran made the reference recordings. The [JP replays](late-branches.py) start with the usual prepared castle approach and normal PSS entrance. Five routes were checked with A inherited before the warp, then with A up throughout. They use controller input alone inside PSS. The measured action, position, speed, facing and wall sequence agree for each route from the indicated first turn through 24 subsequent updates. None produces the paired launch.

## What the fast starts allow

The [static screen](late-branches.cpp) records the first sign-changing turn on each named wall separately. It admits any preceding turns, including paths without 1192. One path can contribute to both rows.

| First turning wall | Observations | With magnitude ≥306 | Highest magnitude | Subsequent updates at ≥306 | Highest westward component in those updates |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1190 | 14,016 | 6,763 | 308.985321 | 12,981 | 284.721802 |
| 1191 | 10,102 | 7,238 | 308.556366 | 11,103 | 84.753868 |

At those speeds, the only subsequent contacts in the model are 5,691 updates with pre-movement contacts after 1190. The largest sum of absolute push coefficients in any of them is 0.00048828125. No later quarter-step contact, sign-changing turn or freefall occurs while retaining 306. Among observations with no earlier sign-changing 1192 turn, the largest first-turn magnitudes are 298.883850 on 1190 and 302.883850 on 1191. This distinction concerns turns. Earlier corrections without turns can still touch 1192.

The screen also logged consecutive radius-50 pushes from 903 followed by either 1034 or 1038 on one movement quarter. Neither pair appeared in the checked continuations. Both pairs can lead to pickups with supplied changes of motion.

Both fastest turns use the [two-poll earlier 982 release](charge-downhill.md). Use its `pads` function with the arguments below and then center the stick. Both first turn at sample 3677.

* **1190** with `(-20,-128,83,62,-78,27,85,110)` gives −308.985321, yaw +20476. The first subsequent quarter-step pushes come on 1034 and 1035 at 3681, already west of the corner, at −304.985321. The return turns on 1201 at 3689, then west on 1014 at 3693. This is the fastest later westward turn after 1190 in the sample, −292.985321 with yaw +17608. It happens at X = −850.598, Z = −4265.960.
* **1191** with `(-25,92,42,-97,111,26,99,-45)` gives −308.556366, yaw +29856. Mario heads mostly downhill. At 3681 walls 1045 and 1041 push him at −304.556366. He keeps the same yaw, slides along the rails and reaches freefall on 3690 at −295.556366, X = 1445.224 and Z = −2607.206.

## Grant one heading change

Keep each eligible position and signed speed. Set the facing immediately after the first sign change on the named wall or wait one neutral update. Require a starting magnitude ≥307 so the next movement retains at least 306. Deduplicate X, Y, Z and speed within each row, then test all 4,096 multiples of 16 for the new yaw. Continue neutral ground motion through speed 306 or the first drop or unsupported step. This samples every sine-table index with low bits zero. Other low bits can affect later reflections.

| Wall | Delay | Positions and speeds | Trials | Freefalls | 903 → 1034 or 1038 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1190 | 0 | 4,981 | 20,402,176 | 1,673,051 | 0 |
| 1190 | 1 | 4,436 | 18,169,856 | 0 | 0 |
| 1191 | 0 | 6,112 | 25,034,752 | 397,257 | 0 |
| 1191 | 1 | 4,019 | 16,461,824 | 0 | 0 |

These **80,068,608 trials** cover 112,954,032 modeled updates. The first change is supplied. None of the freefalls establishes controller access or rules out later airborne control. For a comparison with two supplied headings and greater speed, see the [working JP finishes](late-aim.md).

## Slower approaches

Use the [short template](../air-1044/starts.py) at 3585 with the indicated changes, (0, −120) on 3627 and centered input afterward.

| Case | Stick change | Camera at 3604 | C-up stick at 3626 |
| --- | --- | --- | --- |
| Closest raw quarter | (40, 27) at 3603 | Unchanged | (−23, −77) |
| Closest freefall endpoint | (3, −22) at 3602 | Add C-right | (−41, −113) |
| Fastest later westward turn after 1191 | (127, −40) at 3603 | Add C-right | (−41, −114) |

**Closest raw quarter.** The turns are 1190 at 3690 → 1042 → 1189 → 1042 → 1189 at 3702. This last turn gives +283.646545 and yaw −13562. On quarter two of 3706, moving at +279.646545, the first push takes Mario from X = 928.904053, Z = −5603.145996 to X = 972.149902, Z = −5682.351563. All five pushes in this update come from wall 1038.

**Closest fall.** The turns are 1190 at 3704 → 1037 at 3707 → 1190 at 3710. Mario enters freefall at +272.694366, yaw −12112, X = 933.925049, Z = −5589.243652 at 3714. The next neutral update touches 903 alone. Compared with the [earlier angled return](angled-downhill.md), this moves the actual freefall endpoint 0.222 units west.

**Turning west after 1191.** This line turns on 1191 at 3691, then 1042 at 3695, then 1188 at 3698. The departure from 1188 has −288.161804 and yaw +19862. The westward component is 272.344. Mario is already at X = 2049.185, Z = −5514.636. He goes toward increasing Z and hits 1041 on 3701.

## Scope and reproduction

The eight batches have 102,720 rows including 17 stopped walking variants. They can overlap. Count from the first turn on either named wall for up to 24 subsequent updates, stopping at the first unsupported step, sample 3795, or a starting magnitude below 240. The model uses neutral deceleration. A turn means the final wall that changes the sign of speed. The raw quarter ranking uses distance to the [reference point](README.md#how-much-speed-is-missing-at-this-point) (919, −5600.552) on westbound quarters with positive Z velocity before the quarter's corrections. The freefall ranking uses distance from the resulting endpoint. These are search metrics. No global limit or new Rocq result follows.

Use the [guide variables](../../docs/guide.md). The default JP run needs no scan output. The extra batch varies sample 3603 and the C-up stick near start 18064.

```powershell
$study = "$pss/instrumentation/bypass-1192"
$out = "build/pss-tyler/late-branches"
New-Item -ItemType Directory -Force $out
& $python -B "$study/late-branches.py" $movie
& $python -B "$study/late-branches.py" $movie --refine "$out/short"
```

Use the local surface dump and starts from [the angled approach](angled-downhill.md#search-scope-and-reproduction), [the earlier release](charge-downhill.md#reproduce), [the walking grid](downhill.md#reproduction) and [before 1190](../before-1190/README.md#reproduction). In Ubuntu-24.04 from the workspace root run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include \
    "$study/late-branches.cpp" -o build/pss-tyler/late-branches/screen
cd build/pss-tyler/corner-study
../late-branches/screen ../air1044/starts ../angled-downhill/gen.starts \
    ../angled-downhill/all.starts ../charge-downhill/combined ../downhill/triple \
    ../downhill/walk ../before1190/variants ../late-branches/short
```

Add `-DCHECK_FACINGS -fopenmp` to the compiler command and set `OMP_NUM_THREADS=4` when running the same eight batches to include the optional heading sweep.

The sample extrema refer to rows 14113 and 39909 in `combined`, 590 in `short` and 632 and 351 in `all.starts`. Each result line gives wall, metric, count, count at ≥306, maximum metric (negative distance for proximity), source file and one-based row, starting turn sample and motion, prior 1192 turn indicator, current sample and turn, last contact, number of later turns, resulting X/Z, speed, yaw, velocity X/Z, the estimated push contribution ΔZ + 0.4ΔX and the closest qualifying raw X/Z within that update.

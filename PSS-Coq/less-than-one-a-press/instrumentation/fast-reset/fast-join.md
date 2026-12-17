# Joining the late turns from the fast rear sidestep

**An earlier change to the air sticks puts Mario on 1189 at +300.314941 and yaw −5792.** The [flat-lip route](lip-walk.md) gets closer to the pickup direction. The fast line has 13.590 more speed there, but it is 49.191 units from the comparison point and still needs a large change of direction. No controller pickup was found here.

The [JP replay](fast-join.py) starts at the ordinary PSS window warp after a prepared castle approach, using Kieran’s opening and the floor 982 charge. The nine fixed routes match with inherited A and A up through the tested deceleration segments. The comparison covers sample, speed, facing, position, floor, action and ordered pushes. No new A press or in-stage motion edit occurs. nim identified T11.

## A faster positive exit

Use (−49, −117) throughout 3585–3598, then (−41, −113) at 3599. Use [fast44](../air-1044/starts.py) on 3600–3606, C-up with (−128, −128) on 3607, (0, −120) on 3608, then center. With inherited A keep it held even at center. The turning walls are 1135 → 1007 → 1204 → 1015 → 1200 → 1018 → 1199 → 1026 → 1196 → 1031 → 1184 → 1034 → 1189.

| Sample | Event | X | Z | Speed | Facing |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3614 | Mouth on 782 | −5923.000 | 3827.650 | −375.314941 | 0 |
| 3681 | 1184 | 99.337 | −6732.656 | +308.314941 | +5434 |
| 3685 | 1034 after 1035 | 712.997 | −5823.847 | −304.314941 | −15858 |
| 3689 | 1189 after 1190 | 1864.301 | −5861.513 | +300.314941 | −5792 |
| 3693 | 1045 | 1417.343 | −4900.119 | −296.314941 | −22232 |

The [6249 pickup preparation](../bypass-1192/road-west.md) uses X 1889.306641, Z −5819.151855, speed +312.692230 and yaw −14033. Matching it would require 12.377289 more speed and 8241 yaw units of turn (45.27°) along with the position change. This is a comparison to a demonstrated start. The speed needed at the new position is unknown.

## Other controller arrivals

These examples have enough magnitude to be interesting, but the [1055 route](lip-walk.md) turns on 1200 at negative speed, 1190 at positive speed, 1037 at negative speed and 1189 at positive speed. A matching wall alone can be misleading.

| Replay | Sample | Turn | Speed | Facing |
| --- | ---: | ---: | ---: | ---: |
| west | 3662 | 1200 | +328.383942 | +21564 |
| west | 3676 | 1188 | +314.383942 | −4196 |
| six | 3677 | 1037 | +313.283936 | +15626 |
| early | 3678 | 1190 | −308.927032 | +20476 |
| negative | 3680 | 1189 | −307.525635 | +29392 |

**Keeping −376.783966 exactly.** On the [alternate sidestep](README.md), keep the 3607 C-up stick (11, −39). Adding only C-left on 3604 changes the 3614 Z from 4044.626 to 3852.137 at identical X −5895, speed and yaw zero. The original turns on 1139 and then 1063, missing 1061. The changed line turns on 1135 and then 1007. It does reach 1184 at +321.783966, but at yaw +8508. The useful +5434 heading on the tuned route comes after a longer detour.

## Scope

The [static check](fast-join.cpp) starts on the [two groups of rear X intervals](straight.csv) with yaw reset to zero, speed −383.783966, Y −4587 and Z 6475. Follow the [ground model](../late-1042/search/motion.h) until a drop, unsupported step or the first movement ending below 300 magnitude (3691 at this speed). The 420,895 east starts never push 1055, 1014, 1200, 1190, 1037 or 1189. All 420,893 west starts turn on 1200 at positive speed and push 1189 without turning there. None touches the other four walls. This grants every admitted binary32 rear X, including positions with no controller setup. The result is conditional on the straight reset and model.

The JP batch varies 3585–3599 sticks, shuffles the first fourteen, or changes 3602. It then tests one, five or six walks before the reset, with seventeen final turn requests. It retains 5,040 starts after grouping by rear position and speed and checking the mouth in JP. Their fastest mouth speeds are −376.783966, −372.383942 and −371.283936 respectively. In the same static screen, none touches 1055 or 1014. Of 117 turns on 1189, 80 are positive, the fastest +300.287750. A second screen varies 3599 and the C-up stick. It has 597 starts and 223 positive 1189 turns, including the JP-verified +300.314941. The two screens can overlap. Neither finds a 903 → 1034 or 1038 pair in a single upper movement query. The fixed JP trials check for the pair through the first change from deceleration, magnitude below 260 or 129 movements. These bounded tests are outside Rocq.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace. The first line after setting the script replays the fixed inputs. The others generate optional inputs to the static screen.

```powershell
$study = "$pss/instrumentation/fast-reset/fast-join.py"
& $python -B $study $movie
$out = "build/pss-tyler/fast-join"
New-Item -ItemType Directory -Force $out
& $python -B $study $movie batch "$out/starts"
& $python -B $study $movie tune "$out/tune"
```

With the existing [surface dump](../late-1042/search/README.md) in Ubuntu-24.04 run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/fast-join.cpp" -o build/pss-tyler/fast-join/check
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=3 ../fast-join/check
../fast-join/check ../fast-join/starts > ../fast-join/events
../fast-join/check ../fast-join/tune > ../fast-join/fine.out
```

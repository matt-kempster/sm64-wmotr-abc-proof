# Turning on 1201 without taking 1026

The controller can give Mario the angle to miss 1026. On the slower line he reaches 1201 just **11.599 horizontal units** from the fast line and passes the inner rail without a push. It costs him 26 updates and 29.613 speed by 1201. He drops beside wall 1191 already moving east, away from nim’s T11.

The [JP checks](launch1184.py) use Kieran’s opening, the ordinary PSS window warp after the existing castle approach, and controller inputs only in PSS. The listed checkpoints agree with A held from before entry and A up throughout. No heading is supplied. The controller examples have no box-star pickup.

## Where the lines separate

| Checkpoint | Fast line | Slower bypass |
| --- | --- | --- |
| Facing into 1015 | +18536 after 1204 | +19536 after 1059 |
| Facing after 1015 | +9448 on 3658 | +8448 on 3683 |
| Turn on 1201 | 3661, +329.784, yaw +18402 | 3687, +300.171, yaw +19402 |
| X, Z at 1201 | −1462.919, −5346.155 | −1460.210, −5357.434 |
| Next | 1026 on 3665 then 1184 on 3669 | No inner turn, freefall on 3699 at +288.171 |

The speed difference is already present on 1015. For the bypass, play the east route with (−39, −114), (45, −122), (11, 11) on samples 3601–3603 and C-right with (−6, −5) on 3604. Use C-up with (−72, −125) on 3626, then (0, −120) and center. After 1135 the turns include 1062 → 1211 → 1059 → 1015. On 3699 Mario is at X 1687.125, Z −6269.966. The two camera bits clear on 3700, when 974 and 975 have already pushed him to X 2076.900.

The most promising place to look for time savings is **before 1015**. Reaching the +19536 approach earlier with a compatible position would be useful for testing the drop. Even a faster drop on this line would need a way back west.

## Looking for earlier air

The [ground screen](launch1184.cpp) uses the [same three tables](west1509.md#how-broad-was-the-search) of 7,951,716 starts, including repeats and projected final walks. Follow first-person deceleration through sample 3750 while starting each update at speed magnitude ≥280. Stop at an upper quarter-step contact on 1184 or 1196, a drop or an unsupported step. A drop on the outer contact itself is excluded. A touch counts only a radius-50 push within a ground movement. A turn also requires the model’s sign reversal.

* On **410,343** rows the first turn of 1201 or 1202 was on 1201 with positive speed at least 306. All faced +18402. There were 207,664 first inner turns on 1026 and 202,679 on 1022. Every one of the 410,343 reached an outer turn on 1184.
* The corresponding 19,948 turns on 1202 ranged from +18334 to +18493. For the first turn on either wall at positive speed, no sampled exit faced +18833…+19311, the interval of [glancing angles](air1026.md#what-rocq-excludes) checked for the inner wall. Widen the upper bound to +19500 and there are 127 rows, peaking at +300.171. None reached the fast line’s speed.
* After a touch on 1201, 1202, 1022 or 1026 the screen found 919,739 first drops before an outer contact. None reached 306 speed magnitude. This threshold is a search choice. It does not establish a minimum for T11.

| Drop category, most specific contact wins | Rows | Highest speed magnitude |
| --- | ---: | ---: |
| Turn on 1022 or 1026 | 14 | 287.599 |
| Touch either inner wall without turning on either | 225,974 | 296.537 |
| Turn on 1201 or 1202, no inner contact | 113,706 | 288.171 |
| Touch 1201 or 1202 only, no turn on either | 580,045 | 304.374 |

The rare 1026 turn case works in JP. On 3682 Mario leaves 1026 at +306.599 facing −27373 and takes 1197 → 1031 → 1194 → 1034. He drops beside 1190 and 1191 on 3701 at +287.599. The fastest brush case touches 1201 but turns on **1200**. It falls after 1193 → 1188, at +304.374 on 3686 and Z −2714.347, far from the desired crossing at Z −5667.

## Does the controller change the approach?

For the fast line, slower bypass, rare 1026 drop and a second +304.311 brush, hold each of 256 combinations of B, Z, L, R and C buttons with each of five sticks (center and ±120 on either axis). Start one update before the listed 1201, 1026 or brush contact and continue through 1184 on the fast line or the first drop on the others. All **10,240** trials across both A histories matched their respective baselines for action and motion, including pushes.

The [30 movement changes](controller_transitions.py) gave another 2,340 comparisons around C-up, the turns, the drop and the following input. Earlier changes affected motion. On the fast line, all 480 late trials beginning around 1201, 1026 or 1184 matched the baseline through 3673. None of the four tested lines produced high-speed air or cleared both camera bits at magnitude ≥306 from its listed contact through the observation window. The cameras can clear at slower speeds. These finite checks leave other controller histories and later actions open.

## Reproduction

Use the archive and the rear and bend tables from [west1509](west1509.md#reproduction). In Ubuntu-24.04 from the workspace root run

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/launch1184
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$f/launch1184.cpp" -o build/pss-tyler/launch1184/screen
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=3
../launch1184/screen > ../launch1184/a
../launch1184/screen bend > ../launch1184/b
../launch1184/screen rear > ../launch1184/r
```

In PowerShell use the [JP replay variables](west1509.md#reproduction). Omit `--summary` to skip the model tables or `--menu` to run only the five controller schedules.

```powershell
& $py -B "$f/launch1184.py" $movie --summary --menu
```

# Which controller launches fit the recorded 1585 rebound?

**None of the 3,008 recorded launches screened here has enough time to arrive with both the speed and the facing.** On the left arch we can afford either one separately. On the right Mario cannot turn far enough at all. The [working replay](spent1541_jp.md) still needs a supplied first bounce on 1601. Its later 1541 departure passes this screen for the observed 1585 contact on air movement 40.

## The actual target

The JP record on row 72 of `build/pss-tyler/direct1597-rom/aim.csv` (numbered from zero) has feet at (−6819, −4155.064453125, −497.40478515625), speed +259.4929504394531 and facing −4384. The rebound has just given +37.5 vertical speed. The timer reads 40. Beginning at the most recent launch means we can treat the approach as a single ordinary airborne butt slide. No intermediate landing, launch, earlier rebound, wind, facing reset, ceiling cancel or change of action is included.

For each recorded departure the [screen](aimstarts.py) starts with zero vertical speed. A rebound to +37.5 requires reaching −75 after gravity on that update. This takes at least 19 movements. We keep all contact quarters within 79 units beneath the landing plane, allowing 0.1 of rounding. A valid floor can lift Mario this far due to the 78-unit allowance and integer conversion. The [table](aimstarts.csv) relaxes the exact time, also showing separately how many could have a timer above 30 or exactly 40. No requirement to stay above the road is imposed on the way there.

If the last possible contact is movement n and the shortest yaw change is D, [RorySteering](../../proofs/RorySteering.v) gives three necessary comparisons for the ordinary positive-speed updates.

* D can be at most 513 × n.
* Speed cannot exceed initial speed + 0.16 × n.
* Speed also cannot exceed initial speed + 1.16 × n − D / 256.

The last comparison charges for turning on the same update as acceleration. Each later n relaxes all three comparisons. The bounds assume the stated positive-speed, normal-stick and yaw rounding conditions of the proof. Even if a low start dropped below the fast range, it could not recover to +259 by the tested times via ordinary acceleration.

| Controller records | Starts | Survive height | Also speed | Also turn | Also joint cost |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Left, 1220](rory-arch.md) | 996 | 996 | 720 | 720 | 0 |
| [Right, 1541](right-release.md) | 1,106 | 1,106 | 1,106 | 0 | 0 |
| [Immediate relaunches](../../docs/relaunch.md) | 906 | 451 | 142 | 0 | 0 |

Both posts allow at most 42 movements. The left record with the best joint ceiling uses B with (−46, 111) on 2103. At most +243.732055 remains, at least 15.760895 short. Even combining the best reported left B-only speed, yaw and height across the three exhaustive polls (110,651 airborne outcomes per A history) leaves at most +245.455469. The right records need at least 28,453 yaw units. They have at most 21,546. The two right B-only polls also face +24069 through +25091. Even granting 54 updates leaves them short.

The relaunch records group by landing floor, which may differ from the last ground quarter's support. Floors 977, 984, 985, 1125, 1131, 1132 and 1133 are too low for the full upward speed. Floors 1137, 1138, 1481 and 1483 fail the incoming speed test. Floors 1167, 1168 and 1169 retain a few candidates until we test turning. The groups refer to existing JP controller measurements with Kieran’s opening. No emulator runs were added.

## Granting the 982 return a slide

The [earlier calculator survey](../../docs/return303.md) allowed the game to select butt slide on 121,206 departures even though first-person input was a problem in JP. Only 4,586 survive height, speed and turning together. None can arrive on movement 40.

* The 113,484 eastbound launches from 1541 face too far away. The 3,105 from 1482 and 1483 miss the joint cost.
* Ten from 1263 via 1269 pass those three tests. All start above Z 3880. Their allowed headings for the required final yaw give positive Z throughout, and the [static wall check](aimstarts.cpp) preserves Z ≥3000 at the relevant heights. They cannot come back to Z −497.405.
* The remaining 4,576 from 1510 leave via 1510 or 1511. They would need contact on movement 34 or 35. Passing this screen alone says nothing about wall obstructions, horizontal reach or live floors along the path. In the recorded slow approach the next action was freefall. Freefall cannot produce this first butt-slide rebound.

A further 143,051 high departures from 1584 or 1541 grant a slide even when the facing selector rejects it. All have speed above +303. For the target facing and contact on movement 40 or 41, each heading must be within 513 per elapsed update of the initial yaw and within 513 per remaining update of −4384. The range stays on the positive-Z half of the circle. The [interval test](aimstarts.cpp) includes static wall corrections over the first 16 movements. By then even the lowest Z bound exceeds −289. At subsequent wall query heights ≤−2200, a scan granting every negative-Z push at the original query coordinates preserves Z ≥−497. The required Z is already behind Mario. These checks assume ordinary motion, the same static collision calculator, positive high speeds, and successful quarters. They do not exclude alternative action changes or other controller histories.

## How close are the returns to the nine 1220 queries?

The new test uses integer X 1470 with integer Z −2787…−2783, X 1471 with Z −2785…−2783, and X 1472 with Z −2783. Distances are XZ infima to the union of the nine truncation cells. Z is negative, so each cell's low Z end is open.

We ran the [six-bank calculator](aimstarts982.cpp) on 15,254,833 starting rows under the same conditions as [the 1220 survey](into1220.md). It checks completed deceleration updates through sample 3795, stopping at a drop, unsupported movement or prior speed magnitude below 235. The 22 archived JP drops match exactly. Positions before those drops, and every other trajectory, are projections. The [result table](aimstarts982.csv) gives negative distance or negative yaw error when asking for a minimum. Prefix `nine-` means all nine cells, while the original single cell at X 1470, Z −2787 has no such prefix.

| Projected visits | Count | Nearest horizontal distance to the nine cells |
| --- | ---: | ---: |
| 1220 or 1541 | 7,516,429 | 3.829956 |
| 1220 | 2,118,964 | 5.937988 |
| 1220 at or above +291.264740 | 15,911 | 6.305225 |
| First freefall drops | 5,346,586 | 26.926586 |

The nearest is on 1541 at (1476.829956, −1942.306030, −2783.998291), +297.087128, facing −4196 on 3689, bank 0, batch 350, row 35683. The single-cell comparison at Z −2787 comes within 5.839478 on 1541 and 9.992822 on 1220. Even the closest facing among the 15,911 fast 1220 visits differs by 19,019 units from −23215. The same is true of the 1,233,575 positive first drops passing the generous height and speed test. We grant up to 80 units of snap, a whole final air movement and +0.16 per update there. A drop in freefall keeps its facing under ordinary steering. No fresh butt slide in the required region was established.

## Reproduce

Use the inputs in the [arch](rory-arch.md), [right and relaunch records](../../docs/relaunch.md), [JP positive control](spent1541_jp.md), [return303](../../docs/return303.md) and [six-bank](into1220.md) reports. In Ubuntu-24.04 from the PSS project folder run

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
python3 -B "$src/aimstarts.py" > build/aimstarts.csv
cmp build/aimstarts.csv "$src/aimstarts.csv"
for f in aimstarts aimstarts982; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "$src/$f.cpp" -o "build/$f"
done
cd ../../../build/pss-tyler/corner-study
"$p/build/aimstarts" "$p/build"
OMP_NUM_THREADS=5 "$p/build/aimstarts982" "$src" > "$p/build/aimstarts982.csv"
cmp "$p/build/aimstarts982.csv" "$src/aimstarts982.csv"
```

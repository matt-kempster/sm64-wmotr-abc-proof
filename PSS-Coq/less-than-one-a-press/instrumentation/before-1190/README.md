# Before 1190 · the sample 3695 target

**No controller-only pickup found.** The neutral ground approach from floor 982 has two problems. Too much speed is lost, and the last nine ordinary ground quarters cannot produce the requested state under the static checks below. A prepared route leaving **1041** reaches the requested speed and yaw about **13.17 horizontal units** from that point, at the same sample. It collects the box star with inherited A.

nim found the T11 overlap. Kieran made the T11 and high-speed reference recordings. Samples here start with the prepared castle window approach, normal PSS spawn and the [982 controller prefix](../east-charge/README.md) through 3584. The replays use JP Wafel. A is up throughout or held from before the warp. No new A press occurs inside PSS.

## Controller approaches

The [previous study](../air-1190/README.md) reaches the requested position on 1508 with start 30480. Its 4,552 known pickup speeds at yaw −7505 run from −314.835052490234375 through **−314.6961669921875**. The following speed comparisons use that slower endpoint.

| Approach | Sample | X, Z | Speed | Yaw | Horizontal miss |
| --- | ---: | --- | ---: | ---: | ---: |
| Target | 3695 | 1781.313110, −5630.579590 | −314.696167 | −7505 | 0 |
| 30480 | 3695 | 1781.313110, −5630.579590 | −293.660492 | −11479 | 0 |
| Faster flight and camera change | 3695 | 1781.690308, −5631.419922 | −293.883850 | −11449 | 0.921 |
| Early arrival, start 3 | 3675 | 1734.186768, −5850.307617 | −315.211304 | −24158 | 224.725 |

[The faster controller run](charge.py) uses the first 19 `fast42` sticks in place of the original 30480 flight, C-right at 3604 and C-up with (−24, −70) at 3626. It still turns on 1190 at 3690, 1042 at 3693 and both 1190 and 1189 at 3696. At the target time it is **20.812317 short and 3944 yaw units off**. It misses T11 through 3700 with either A history.

For the measured release at −401.120728, take the most favorable ordinary backward steering every air update and disregard position. With 19 air moves, three holds, 20 flat walking losses and 69 deceleration losses, the binary32 calculation caps the 3695 magnitude at **293.970490**. This only improves the faster run by 0.087. Achieving the target under the same earlier losses requires saving at least 21 of those 69 deceleration updates or finding a way to offset the losses.

## Why the exact position is obstructed

[Reverse check](reverse.py) · [JP comparison](drop.py) · [Rocq module](../../proofs/Before1190.v)

The exact state is deceleration on floor 1508, Y −2262.933350. Work backward at the requested negative speed and yaw. With ordinary first-person deceleration and no intervening pushes, the binary32 inverse gives these positions.

| Ground quarters before 3695 | Floor | X | Y | Z |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 1040 | 1317.991699 | −2150.274902 | −5103.351074 |
| 8 | 1516 | 1369.637207 | −2258.747803 | −5162.120117 |
| 4 | 1509 | 1575.980835 | −2267.179199 | −5396.925293 |
| 0 | 1508 | 1781.313110 | −2262.933350 | −5630.579590 |

The first step down is **108.472900**. Mario leaves the ground when the new floor lies more than 100 below him. His horizontal coordinates still match eight quarters before the target, but he stays at the rail's height. Even across the full 4,552-speed interval, the drop is at least **108.325928**.

* **Rail trial.** Supply the rail point and place the isolated quarter first in a fresh update at the same movement speed. JP immediately enters freefall without a push. Two neutral updates later Mario is at Y −2154.274902, still 108.658 above the target. He lands on 1177 next. Across 104,976 pairs of inputs per A history, the minimum Y after two updates stays −2154.274902. Each input combines 81 sticks with neither button, B, Z or B+Z.
* **Road trial.** Supply the 1516 point after 3693, speed −316.696167 and yaw −7505. The next two updates reach the exact target. With steering adjusted for this camera, Mario gets the 903/1034 pair at 3700, lands on 1033 at +307.769226, presses Z only at the box and takes its star at 3873 with inherited A. This checks the continuation from the far side of the drop.
* **Other pushes.** The static reverse check searches for the last wall contact, including pre-movement corrections and simultaneous pushes. Across the speed interval, only double hits on 1041 and 1045 survive horizontal clipping at seven or eight quarters back. Their required query heights are incompatible with the preceding floor or preceding query. Without such a contact the drop is forced.

The static exclusion assumes the last nine quarters complete as ordinary grounded first-person deceleration with unit losses, fixed yaw between turns, no extra movement, and the local static mesh. It uses floor normals Y in [0.97,1], vertex height ranges intersecting [−2700,−1900], wall query Y in [−2500,−1800], at most one test of each triangle per query against the same input center, 0.1 tolerance for plane distance and projection, and 0.05 per axis for accumulated wall output error. The interval check encloses the inverse displacements, including rounding. A prior airborne transition, a different action, altered collision order, dynamic geometry or another target needs its own analysis.

## What Rocq checks

[Before1190.checked](../../proofs/Before1190.v) feeds [pss_speed_boundary](../../proofs/MainTheorem.v). The checks use both US and JP generated collision maps, the trigonometric tables, the floor-height expression and the ground-drop comparison. At the slower endpoint, the supplied floor sequence reproduces the requested horizontal bits if ground movement continues. The actual height comparison is true at both possible integer landing probes for the drop. The branch prevents that ordinary continuation in the JP comparison.

For travel along yaw −7505, the projection theorem measures distance back from the specified target to the planes of 1041, 1045, 1037/1042 and 1190/1189. For **any integer number of ground quarters**, the reconstructed distance is outside [20,54]. Thus a final correction ending 24 or 50 units from those planes cannot account for the point with at most four units of net normal error. This uses the [ground travel relation](../../proofs/Direct1042.v), grade in [0.97,1], speed magnitude at least 314, and at most 317 for legs of up to eight quarters. Simultaneous pushes need not end at a single radius.

The schedule theorem uses the [East release assumptions](../../proofs/ChargeLimit.v). Allow net losses as low as 0.849 per air update and 1.099 per walk, three holds and one per deceleration update. With the reset sideways component at most 28.27 in magnitude the final speed magnitude must be below 296. At most one sideways gives **below 294.02** and allows at most 48 deceleration losses to retain 314.696167. The theorem assumes the loss schedule. It does not establish which actions all inputs take.

These are conditional Rocq results. The enumeration of inverse positions, simultaneous-contact clipping, controller histories and pickups are separate checks. The project audit passed on all 24 proof modules with four allowed foundations and no project-local axioms.

## Bypassing the obstruction

[Eight-turn and late-entry replays](eight.py) · [Earlier 1041 approach](alternative.py) · [Reverse test for that approach](prior1961.py)

The eight reflections are **1050 → 890 → 1048 → 1183 → 1044 → 1186 → 1041 → 1189 → T11**. The final reflection also touches 1190. All three assisted replays below reach −314.696167 and yaw −7505 on 1508. None needs a new A press. The identical inputs with A up reach 1033 but miss the box.

| Preparation | Motion checkpoint | Horizontal miss from 30480 | T11 | 1033 | Pickup |
| --- | --- | ---: | ---: | ---: | ---: |
| Supply position and motion before 1050 at 3674 | 3695, X 1769.960815, Z −5623.889648 | 13.177 | 3700 | 3702 | 3873 |
| Supply only motion at controller position 1630 before 1044 at 3686 | 3695, X 1769.957031, Z −5623.906250 | 13.172 | 3700 | 3702 | 3873 |
| Supply only motion at controller position 1961 before 1041 at 3680 | 3684, X 1769.925537, Z −5624.041504 | 13.131 | 3689 | 3691 | 3862 |

**Start 1630** uses `via1136`, (65, 82) at 3603 and C-up (118, 6) at 3612. At 3686 Mario is at (1487.043213, −2126.255615, −4239.213379) with −301.388733 and yaw 29856. Supply +323.696167 at yaw −19971. He leaves 1044 at −322.696167 and yaw −11597, 1186 at +319.696167 and yaw −20519, then **1041 at (1358.281128, −2258.348877, −5155.446777), −316.696167 and yaw −7505**. This last point provides a concrete target for further searches. Mario lands on 1033 at +307.934662 and presses Z at 3759 to attack the box.

**Start 1961** reaches (1825.460083, −2202.131104, −4886.706055) with +304.625183 and yaw −4196. Supply +318.696167 and yaw −20519. Changing either field alone fails. The 14.070984 speed gap is smaller, but the facing change is almost 90°. At this exact point the lowest supplied speed has no binary32 inverse across X = 2048 on the fourth reverse quarter. Over the 4,552 magnitudes shifted up by four, the surviving six-quarter inverses all require a drop over 106.75 from 1180 to 1621. This is a conditional static check. Only the lower endpoint was used for this pickup.

**Next target.** Try entering the 1041 departure region from 1186 at positive speed near +319.696 and yaw −20519. Vary the contact position along 1186. The earlier 1041 departure permits the correct motion and timing while avoiding the drop on the exact 30480 line. The tested controller approach to 1044 still has the wrong sign, heading and magnitude.

## Search scope

[Controller variants](starts.py) · [Ground screen](turn.cpp) · [Heading test](yaw.cpp) · [Joins](connect.cpp) · [JP checks](check.py)

* In addition to the [40,854 starts](../air-1044/starts.py), vary each of the sticks at 3621 and 3626 independently over all 65,536 raw pairs, leaving the other inputs fixed. Of these, 32,687 and 65,311 respectively retain at least 314 magnitude in deceleration at 3627. Deduplication on position, speed, yaw and floor leaves 522 movement states across the two batches.
* The static model keeps 21,014 original and 353 additional starts in deceleration through 3695. Only 28 and 10 respectively end within 100 horizontal units. With a unit loss per update from each start, the highest hypothetical 3695 magnitudes across the batches are 295.783966 and 293.660492.
* Among the original starts the closest earlier state with enough negative speed is start 3 at 3675, confirmed in JP. [The heading test](yaw.cpp) takes all 71 distinct negative arrivals within 400 units before 3690 with at least the requested magnitude. Supply each of 65,536 yaws. Of 1,550,853 immediate turns on 1190 or 1189, 1,496,135 touch 1190. None gets airborne in the next six ground updates.
* At sampled positions before 3690, within 400 units of an eight-turn checkpoint, supply the corresponding speed and facing and allow timing shifts. Follow the remaining turn sequence to the paired launch. All 90 model hits are confirmed through the pair in JP with inherited A. The unmodified continuations do not get the pair within those same horizons. Only the individual finishes listed above are checked through pickup.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace root. Keep the movie, surface dump, generated searches and binaries local.

```powershell
$study = "$pss/instrumentation/before-1190"
$out = "build/pss-tyler/before1190"
New-Item -ItemType Directory -Force $out
& $python -B "$study/charge.py" $movie
& $python -B "$study/drop.py" $movie --sweep
& $python -B "$study/reverse.py"
& $python -B "$study/alternative.py" $movie
& $python -B "$study/prior1961.py"
& $python -B "$study/eight.py" $movie
& $python -B "$study/../air-1044/starts.py" $movie "$out/starts"
& $python -B "$study/starts.py" $movie "$out/variants"
```

In Ubuntu-24.04 from the workspace root, use the [existing local surface dump](../late-1042/search/README.md).

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/before-1190
out=build/pss-tyler/before1190
for tool in turn connect yaw; do
  g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/$tool.cpp" -o "$out/$tool"
done
cd build/pss-tyler/corner-study
d=../before1190
"$d/turn" < "$d/starts" > "$d/turn.out"
"$d/turn" < "$d/variants" > "$d/variations.out"
"$d/connect" < "$d/starts" > "$d/connect.out"
"$d/connect" < "$d/variants" >> "$d/connect.out"
OMP_NUM_THREADS=5 "$d/yaw" < "$d/turn.out"
```

Then run `& $python -B "$study/check.py" $movie $out` in PowerShell. For the PSS capstone use the [project build and full audit](../../docs/guide.md#checking-the-speed-proof) under Ubuntu.

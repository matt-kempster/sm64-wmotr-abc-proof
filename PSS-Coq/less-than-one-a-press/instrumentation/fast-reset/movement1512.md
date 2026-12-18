# Movement checks after the floor 982 charge

**The kick can put Mario on 1511 at −309.328094 with inherited A.** He turns east on 1038 on the next update. The best kick return to 1184 in these tests reaches +288.273712 at yaw +8508. The faster [ordinary return](front1191.md#the-direct-finish) remains preferable for reaching 1184. None of these controller branches reaches the paired contact at nim’s T11. A complete controller pickup remains open.

These JP runs start with the prepared castle approach, ordinary window warp, Kieran’s opening and the floor 982 controller charge. No in-stage speed or heading is assigned. A starts held or up and is never pressed anew. The static angle check below is separate. All counts describe finite tests outside Rocq.

## Completing the interrupted comparison

The [timing check](movement1512.py) uses the two [1512 arrivals](yaw1512.md) and the direct [1184 route](front1191.md). At every sample from 3601 to 3684 inclusive replace two to four consecutive polls with one of the [24 standard alternatives](controller_transitions.py). Resume the original schedule by sample. Check through 3700 or area exit. The 12,096 attempts include both A histories, repeated controls and overlap with earlier studies.

| Row | Original checkpoint | Motion changed there, held / up | Latest effective start there | Latest start changing motion with both speed and XZ travel ≥306 in magnitude on a changed update |
| --- | ---: | ---: | ---: | ---: |
| 1 | 3678 | 243 / 255 | 3612 | 3611 |
| 9043 | 3679 | 261 / 274 | 3613 | 3612 |
| 14485 | 3674 | 167 / 167 | 3608 | 3607 |

Motion includes XYZ, velocity components, signed speed, facing, floor and ordered pushes. Each checkpoint is scored only when the trial still has an observation. The only motion change starting on each of the last effective samples was the neutral (7, 0) choice, which stopped Mario. No variant matched the corresponding assisted target within 1 XZ unit, speed tolerance 0.001 and the requested yaw or working yaw bin. None produced the pair or the box-star pickup in the observation period.

**Steering returns too late.** Four changes starting on 3684 on row 1 reach into freefall. They change subsequent motion, leaving the earlier 1512 arrival intact. The [JP comparison](check_kickturns.py) independently tests (−120, 0) and (120, 0) on each original poll from the checkpoint through the first air input. Both produce the same motion as neutral through takeoff. They first differ when both camera flags clear on the next update. Steering along the direction of travel can regain speed over the void.

| Row | Freefall begins | First steering | First recovery to +306 | X, Z at recovery |
| --- | ---: | ---: | ---: | ---: |
| 1 | 3686 | 3687 | 3697 | 130.047, 375.178 |
| 9043 | 3687 | 3688 | 3710 | −1299.857, 3763.943 |
| 14485 | 3688 | 3689 | 3711 | 7144.017, 2325.896 |

The direct line needs the turn on 3674. The later air steering starts 15 updates after that and leaves the facing at +7978. All three flights hit the level boundary.

## Changing the kick and the landing together

The [two-stage replay](kick1512.py) tries B + C-up on each poll from 3607 through the original C-up sample. With A held, steer opposite facing for 11 polls, adjusting to the camera with yaw offsets 0, ±2048 or ±4096. Of 60 kick attempts, 40 end in freefall land at Z > 4067 and speed below −345. Center after landing, start each of the 24 alternatives one to six updates later, then center. Stop on area exit, at 3720 or once both speed magnitude and horizontal velocity magnitude fall below 270 at least ten updates after landing.

| Original row | Branches | Horizontal velocity ≥306 six updates after landing | Also traveled ≥306 that update |
| --- | ---: | ---: | ---: |
| 1 | 2,160 | 187 | 77 |
| 9043 | 2,880 | 252 | 87 |
| 14485 | 720 | 85 | 30 |

The fastest row 1 variant with the zero offset and early C-up four updates after the 3617 landing walks at −374.425873 and travels 372.426 on 3623. The equivalent 14485 sequence walks at −374.217316 and crosses the chute at −367.217316 on 3628. Its turn on 1188 gives +308.217316, yaw −4196. Every observed fast chute crossing in these 5,760 attempts had yaw zero. The last sidestep still sets the direction.

## Steering toward 1038 or 1184

The [broader trials](kickturns.py) vary the first walk and the kick, center for three landing updates and test six one- or two-walk C-up endings. The [ground model](kickturns.cpp) follows the resulting controller deceleration states through the first unsupported step, drop, speed magnitude below 265 before a step or sample 3750. Grouping uses XYZ, speed, facing and floor within each row. Different rows may overlap.

* With camera-adjusted offsets −12288…12288 in steps of 32, 6,921 kick prefixes and 41,526 endings gave 29,435 retained starts. Over 1,011,769 modeled movements, 663 turns occurred on 1038. No positive 1184 turn or paired T11 contact appeared.
* For a mostly neutral kick, vary stick X at 3602 and stick Y on landing. The 11,712 landing trials and 70,272 endings gave 32,550 retained starts. Over 1,664,838 movements the model found 1,688 positive 1184 turns, including 1,449 at +8508 and 239 at +5434. None gave a pair.

**Could a late turn alone fix the first group?** Take each distinct XYZ and signed speed recorded on floor 1511 with magnitude at least 306. On each of 1,303 such states, supply each of the 65,536 yaws once in the ground model and keep the signed speed. Follow up to four movements or the first unsupported step or drop. Zero of 85,393,408 trials reached consecutive upper pushes on 903 then 1034 or 1038 in one quarter. This check permits unavailable headings. It does not test a different entry point, sign change, mid-step action change or longer return.

## Verified controller examples

The [fixed JP replays](check_kickturns.py) reproduce four selected results. The [calculator](../../docs/wall-orders.md#results-from-the-controller-searches) includes the full [stick schedules](../../docs/controller-studies.json). Each kick uses B and C-up with A held. A up with the same pads gives moving punch on the first two and stationary punch on the last two at the attack poll.

| Calculator example | Sample | Event | Signed speed | Yaw |
| --- | ---: | --- | ---: | ---: |
| Kick · 1511 from row 1 | 3686 | 1511 at X 892.746, Z −5765.743 | −309.328094 | +31702 |
| Same | 3687 | 1038 at X 977.499, Z −5679.431 | +308.328094 | +23410 |
| Kick · 1511 from 14485 | 3686 | 1511 at X 902.434, Z −5762.070 | −308.251038 | +31702 |
| Same | 3687 | 1038 at X 986.152, Z −5674.706 | +307.251038 | +23410 |
| Kick · return to 1184 | 3691 | 1135 → 1007 → 1204 → 1015 → 1201 → 1026 → 1184 | +288.273712 | +8508 |
| Kick · 1184 to 1189 | 3713 | 1184 → 1038 → 1189 | +267.394196 | −5792 |

For the first two, use (−78, −124) on 3607, kick on 3608 and adjust the stick through 3618. Center on 3619…3621. Walk with C-up and (120, 0) on 3622, then use (0, −120) on 3623 and center. Mario reaches 1192 before 1038. The direct 14485 prefix now takes a different route and skips 1184. On the faster line the 1038 update moves only 120.966 XZ units and the next moves east to X 1211.965.

The +288.274 return improves the [previous kick example](fork-kick.md#changing-the-attack-timing) by 0.389 speed. The unmodified 14485 route reaches 1184 at +321.587463 on 3669. The kick still costs 33.314 at that wall and leaves the same yaw. Another 312 timed alternatives per example, 1,248 total with A held, produced no pair through 15 updates after the selected wall or earlier exit. None starting in the six updates before the wall through one update after it changed the measured motion.

**Next comparison.** Keep the original speed on 14485 and look for a different approach to 1026 or an earlier departure from the road before 1184. Require a useful westward velocity at launch height. A kick that spends ten updates against 735 and a turn first attempted on the sampled 1511 positions are poor fits for that goal.

## Reproduction

Use the [guide variables](../../docs/guide.md) in PowerShell from the workspace root.

```powershell
$f = "$pss/instrumentation/fast-reset"
foreach ($row in 1,9043,14485) {
    & $python -B "$f/movement1512.py" $movie $row
    & $python -B "$f/kick1512.py" $movie $row
    & $python -B "$f/kickturns.py" $movie $row
    & $python -B "$f/kickturns.py" $movie $row --coast
}
& $python -B "$f/check_kickturns.py" $movie
```

In Ubuntu-24.04 with the [surface table](../late-1042/search/README.md), run

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$f/kickturns.cpp" -o build/pss-tyler/movement1512/turns
cd build/pss-tyler/corner-study
d=../movement1512
cat "$d/starts1" "$d/starts9043" "$d/starts14485" | OMP_NUM_THREADS=6 "$d/turns" --headings
cat "$d/coast1" "$d/coast9043" "$d/coast14485" | "$d/turns"
```

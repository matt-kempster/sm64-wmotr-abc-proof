# Can Mario turn toward T11 after a fast drop?

**The useful new connection is a jump kick, three neutral landing updates, a walk at −347.029 and a second turn into freefall at −345.929.** It works on floor 1787 with inherited A. The first walk is pinned against two walls and the exit is too low. A separate fast return to 782 has the opposite problem. It gets back onto the road, but the slope forces a slide. No tested line combined the two advantages.

These are bounded JP controller replays and a separate calculator survey. There is no new Rocq theorem here. The castle approach is prepared. The level starts with the standard window warp and floor 982 charge, with A already held across entry or up throughout PSS. No new A press or in-level state edit is used. nim identified T11. Kieran developed the reference recordings.

Throughout, speed is signed forward speed. Horizontal distance uses the single reference point X 919, Z −5600. The monitored contact is an ordered push on 903 followed by 1034 or 1038. Even a small distance from the point need not produce that contact. Speed magnitude 306 is a search threshold based on previous finishes. It is **not** a universal minimum.

## Changing the reflection before takeoff

The [earlier survey](slide-gate.md) focused on 770 → 779 → 770. The [new search](../instrumentation/fast-reset/drop_direction.cpp) allows any opening order. It follows first-person deceleration to the first drop, an unsupported step, sample 3795 or an update starting below 240 speed magnitude. It looks for the ordered upper pushes within a ground quarter-step. For each drop it compares the signed horizontal velocity with the direction toward the reference point.

| Calculator result | Archived starts | New walking choices |
| --- | ---: | ---: |
| Starts followed in deceleration | 133,342 | 1,248,369 |
| First drops | 60,164 | 299,633 |
| Unsupported, e.g. outside the road model | 49,405 | 800,035 |
| Time or speed cutoff | 23,773 | 148,701 |
| Drops with speed magnitude ≥306 | 597 | 5,518 |
| Highest Y among those | −2692.000 | −2692.000 |
| Drops at Y ≥−2447 | 59,395 | 293,118 |
| Fastest magnitude at that height or above | 303.214 | 304.311 |
| Drops there with magnitude ≥300 | 5,426 | 14,221 |
| Of those, moving closer at takeoff | 0 | 0 |
| Smallest angle to the target among those | 146.432° | 146.433° |

The height screen allows 78 below the low edge of floor 1510 at Y −2369. It is a generous comparison for ordinary descending flight. A positive dot product would mean the initial velocity points into the half-plane toward T11. The angle test ignores later wall pushes and action changes. Neither calculator run saw the ordered contact. Duplicated states and unsupported steps prevent interpreting the counts as route probabilities or exclusions.

[Walking prefixes](../instrumentation/fast-reset/turn_before_drop.py) came from 3,573 distinct held-A JP observations on the flat room floor. The calculator used 7,784 raw-stick directions relative to each recorded camera, one stick per distinct final walking turn, preserving all 16 yaw bits. Of 1,511,811 prefix and turn choices, 1,248,369 passed the last-walk support screen, including 891,904 modeled sidestep resets. The calculator approximates the walk using the ground step, backward speed update and wall response. The counts describe its predictions. Only selected rows were replayed.

### What actually happened with controller inputs

All ten [saved lines](../instrumentation/fast-reset/drop-cases.json) reproduced the predicted wall order, drop sample, position, speed, facing and floor on [both JP replays](../instrumentation/fast-reset/drop_checks.py). The request and first-person input bits were set on the drop and cleared on the next update in every case. Here are five examples.

| Last turns | Drop | Speed | Facing | Y | XZ distance | Initial angle |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 770 → 785 → 1140 | 3671 | +312.456 | +13070 | −3023.006 | 3172.597 | 61.739° |
| 1194 → 1187 | 3682 | +303.815 | −4196 | −1944.900 | 2908.147 | 146.437° |
| 1193 → 1188 | 3686 | +304.311 | −4196 | −1942.506 | 2932.354 | 146.524° |
| 1019 → 1198 | 3684 | −304.884 | −23661 | −2739.584 | 1248.852 | 47.887° |
| 1190 → 1037 → 1190, nearSpeed | 3714 | +272.995 | −12126 | −2368.748 | 19.118 | 62.833° |

* The first line replaces 1130 with **785**. On batch10-6917 use (78, 48) on 3602 and C-up (−56, −124) on 3627. Use (0, −120) on 3628 and center. After 770 → 779 → 770 → 785 → 1140 Mario takes off heading east, but Z velocity is +98.012 when the target is toward negative Z. He is already 654 below 1510.
* The fastest high drop comes from **1136 → 1009 → 1200 → 1193 → 1188**. Use the via1136 opening, (−66, 24) on 3610, C-up (−7, 8) on 3611, (0, −120) on 3612 and center through 3686. The [air acceleration replay](../instrumentation/fast-reset/drop_gain.py) chooses the fastest of 40 full sticks on each of the next 20 updates. **On 3698 Mario reaches +306.079 at Y −2206.506**, above the low edge of 1510, while his horizontal distance increases to 6319.149. The 1187 line first passes +306 on 3697 at Y −2364.900, distance 7180.499. Both histories agree. Ordinary lateral control changes the velocity by at most 10 sideways per update and keeps the facing. It cannot accumulate a 146° turn.
* A different line reaches **18.342 horizontal units** from the reference at +272.949 and Y −2368.881. The nearSpeed row gains 0.046 speed and adds 0.776 distance. Neither produces the wall pair.

Each of the ten cases also got the [30 standard movement alternatives](../instrumentation/fast-reset/controller_transitions.py) at the C-up walk, last reflection, drop and following poll. Per A history, 883 of 1,200 local eight-update trials changed the observed action, pose or continuation. Neither the ten baseline continuations through 32 updates after the drop nor the local comparisons registered the contact, box break or pickup. No walk or landing action of magnitude ≥300 appeared after the original drop sample within these windows. Early windows can end before the drop. Longer continuations are a separate test.

## Which landings give another walk?

[Three chute departures and seven later drops](../instrumentation/fast-reset/air-landing.md) were tested separately in JP. Counts below are per A history unless qualified.

* On the tight 7716 return Mario enters freefall at −373.751 on 3614. Stick (−23, 118) lands on 782 at **−372.887** one update later. Across three departures, 82 of 195 air inputs immediately returned to 778 or 782. Zero through three neutral polls followed by an aim produced zero walks in 3,936 attempts. All 7,790 two-update comparisons stayed in butt slide on both updates. The second magnitude never exceeded 99.048.
* The [delayed landing test](../instrumentation/fast-reset/chute_follow.py) varied the next air input on all 113 first-poll misses. Each got 65 sticks with and without B on the second poll, then center through poll six or landing. Of 14,690 branches, 1,591 reached freefall land and 1,760 reached dive slide, all on the second poll on 778 or 782. The other 11,339 remained airborne through poll six. For example, on 7716 use center then (−15, −35) to land at −368.731. Add B on the second poll to land in dive slide at −353.731. All 3,351 landings got the first two polls of the 30 movement alternatives. Of 100,530 trials, 47,730 began with a fast butt slide and 52,800 with a fast dive slide. **None retained magnitude 300 on the second update.**
* At seven later drops no speed magnitude ≥306 landing appeared in 420 movement trials through 32 polls. All 195 constant-stick tests after 1140, 1019 and 1156 entered backward air knockback and fell to −16 on the next centered update. On the separate 1198 line immediate Z reached 1020 at zero speed. The earlier flat 1790 control produced 12 fast walks in 48 attempts with inherited A, all after three neutral polls.

The [static support check](flat-supports.py) found 61 non-death floor triangles meeting the slide-terrain flatness threshold. The nearest, 1359, projects only 502.255 away but sits at Y −1387. For descending flight from Y ≤−1466 with no height gain before an ordinary first landing, the nearest remaining candidates are 1375 and 1381. Even allowing the 78-unit floor query tolerance and integer XZ truncation, the post-push query must be **more than 3161.372 horizontal units** from the reference. For the lower 785 route the bound exceeds 5956.171. This only covers adopting a new static, flat floor. It leaves open a slide on a slope, a retained old floor under a low ceiling, ledges, objects and later height changes.

## Alternatives to sustained first-person deceleration

The [east-side controller sequences](../instrumentation/fast-reset/unlocked_chain.md) separate two useful effects.

1. **Keep steering in freefall.** The walk past 696 on 3632 needs no C-up. Both histories sustain at least 321.283 XZ travel per update for 41 updates. The best horizontal pass among 994 continuations per history reaches (784, −6396, −5711.895) at −322.501. It misses by only 175.344 in XZ, but the low edge of 1510 is 4027 above Mario. All 374 ordinary static floors extending east of X −5128 have vertices at least 849 above takeoff.
2. **Turn again after landing.** With inherited A, branch before 3631. Use (0, 127) through 3634 with B on 3631 and 3633 only, then (0, 110) through 3641. The jump kick lands on 1787 at −348.129. Center for 3642–3644. On 3645 use (−58, −127) to walk at −347.029 and yaw −6392, pinned by 696 and 732. On 3646 use (120, 0) to leave at −345.929 and yaw −4344. Centering one poll too long stops Mario. B with (0, 110) on 3645 starts another jump kick at −347.179. The A-up comparison produced no corresponding fast landing.

**Stopping point.** The complete controller-only pickup remains open, as does impossibility. When revisiting, start from the known 1790 walk and vary the last airborne stick and first walk together. Screen for actual displacement on the walk, a second turn and support for another update before ranking speed. The 1787 example shows why a large speed reading alone is a poor success criterion. The flat-support screen favors arranging the extra turn earlier, before entering the steep road around T11.

## Reproduction

From the workspace with the existing JP Wafel runtime and local controller movie, the following use the saved inputs. No calculator rerun is needed.

```powershell
$root = 'reference-sm64-wmotr-abc-proof'
$study = "$root/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$python = "$root/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/drop_checks.py" $movie --menu
& $python -B "$study/drop_gain.py" $movie
& $python -B "$study/air_landing.py" $movie
& $python -B "$study/chute_follow.py" $movie
& $python -B "$study/unlocked_chain.py" $movie --sweep
python -B "$study/../../docs/flat-supports.py"
```

For the full survey, prepare the [archived starts](bend1200.md), [Fixed Camera inputs](steering-390.md), [angle table](joint-landing.md) and [road data](wall-ranges.md#reproduction). Run `& $python -B "$study/turn_before_drop.py" $movie` in the same PowerShell session. From the workspace in Ubuntu-24.04 run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/drop-direction
g++ -std=c++17 -O3 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include \
  "$study/drop_direction.cpp" -o build/pss-tyler/drop-direction/scan
cd build/pss-tyler/corner-study
cat ../bend1200/bank ../bend1200/aim ../fixed-r/held.starts | ../drop-direction/scan > ../drop-direction/archive
OMP_NUM_THREADS=3 ../drop-direction/scan ../drop-direction/seeds ../joint3603/angles > ../drop-direction/new
```

In walk mode the file retains selected candidates. Totals on standard error cover all starts. Parallel row order can vary. Use `--record` on `drop_checks.py` only to regenerate the named examples from the local search files.

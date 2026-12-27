# Reaching T11 without turning on 1191

**The controller can deliver either the speed or the facing for a pickup at two different places.** After 1184, changing only facing gives a pickup with inherited A. After the second 1189 turn, increasing only speed gives another. Neither change has been achieved by inputs alone. A local ground-motion check rules out three specific arrivals under its assumptions.

nim found T11. Kieran made the reference movies. The JP replays use a prepared castle approach, ordinary window warp and the [floor 982 charge](../east-charge/README.md). No new A presses occur in PSS. A held before entry is the primary case. The unchanged and assisted finishes also run with A up from entry. Each sample names the end of an update.

## What happened before 1038

On the [original 1191 route](late-aim.md#the-target-after-1191), the last positive speed **before** 1038 is +316.556366 at 3669, before turning on 1192. The turn on 1192 makes it negative. Just before 1038 at 3673 Mario has −312.556366. The 1038 turn produces +311.556366 at yaw +23410, east and uphill. At 3677 the 1191 turn makes it negative again. Skipping 1191 alone does not give the required westward heading.

The target at 3679 is X = 1294.105225, Z = −5689.020508, speed +315.683746 and yaw −13952. The [static search](positive-join.cpp) compares positions without an earlier sign-changing 1191 turn. The [JP comparisons](positive-arrivals.py) reproduce these rows with both A histories.

| Closest within the indicated group | Sample | X, Z | Horizontal miss | Speed | Yaw |
| --- | ---: | --- | ---: | ---: | ---: |
| Positive at 3679, row 36195 after 1199 | 3679 | 1356.579, −5714.004 | 67.284 | +306.081665 | +14494 |
| Positive at least as fast as the target, row 25563 after 1184 | 3674 | 1228.347, −5668.332 | 68.936 | +316.783966 | +8508 |
| Above +306 after 1038, combined row 44261 | 3675 | 1240.909, −5854.439 | 173.762 | +310.982819 | +23410 |
| Any positive, angled row 816 after 1190 | 3706 | 1318.361, −5713.831 | 34.697 | +281.135712 | −8715 |
| Either sign, generated row 779 after 1197 | 3691 | 1292.910, −5691.630 | 2.870 | −296.529938 | −20589 |

The 2.870 miss is deceptive. With negative speed and negative yaw Mario moves east. None of the neutral returns in the eight batches gives either consecutive 903 → 1034 or 903 → 1038 in the same upper wall query.

## A pickup by supplying only facing

Use the [fork template](../air-1044/starts.py) from 3585 through 3608. Replace the stick on 3602 and on the C-up tap at 3607, then center after 3608. Both routes turn on 1184 at 3669. At 3674 Mario is on 1509, Y = −2347.501221, facing **+8508**. The [JP test](positive-join.py) then supplies only the facing. No position, speed, camera, action or floor is changed.

| Row | 3602 | 3607 | X, Z at 3674 | Speed | Pair on 3675 with yaw −14000 |
| ---: | --- | --- | --- | ---: | --- |
| 36145 | (61, −71) | (−76, −51) | 1220.071289, −5667.726562 | +316.329895 | 903 → 1034 at +315.329895 |
| 36437 | (97, −114) | (−116, 23) | 1220.102905, −5667.730469 | +316.331543 | 903 → 1038 at +315.331543 |

For each position all 16 integer facings **−14000 through −13985** share a movement bin and collect with the same inputs. Center on 3675, play the 58 sticks in the script, tap Z on 3734 and center. Mario lands on 1033 at 3677, breaks the box at 3736, spawns its child star at 3745 and uses that same child in pickup action 0x1904 at 3848. This gives **32 of 32** held pickups. All 32 A-up comparisons land but leave the box intact. Sampling all 4096 facing bins with inherited A gives seven airborne pairs at each position, −14096 through −14000 by 16. A pair alone does not establish a pickup.

The unchanged 36145 reaches X = 1445.706, Z = −5454.875 on 3675 without touching a wall. Turning to −14000 requires a change of 22,508 yaw units, about **123.64°**. The [late controller checks](positive-controls.py) found no change in position, velocity, speed, facing, action, floor, two camera bits, camera mode or wall order through 3675. For each row test inherited A, release at the first changed sample and stay released, or A up throughout. Each case has 9,472 plans, **56,832 in total**. Start on 3669 through 3675 with each of 256 B, Z, L, R and C-button combinations, holding, alternating with zero or alternating with its complement while cycling sticks. Also test all 64 × 64 pairs without C-left or C-right on 3674 and 3675 with opposite diagonal sticks. This leaves changes earlier in the route open.

### Watch the 1509 turn

For a demonstration of an actual box-star pickup, I’d pick row **36437**. It uses the speed Mario already has at the position he actually reaches. The remaining gap is a big one. He needs to turn about 124° in time for the next update. The controller tests above haven’t produced that turn.

The three local videos are in `build/pss-tyler/turn1509-film/` in the workspace. The JP recording starts PSS through level select with A already down. Mario holds it throughout. The right panel marks the one change inside the course, from facing +8508 to −14000 after sample 3674. The game supplies the sound. The speed, facing, position and action readings match the separate JP replay on every sample from 34 through 3965.

| Video | What to watch for |
| --- | --- |
| `PSS-T11-Full.mp4` | Entry through the star dance at normal speed. The release from 982 starts at 1:59.77. The last unedited sample is at 2:02.73. The box breaks at 2:04.80 and Mario takes its own star at 2:08.53. |
| `PSS-T11-Finish.mp4` | The same finish from sample 3560. Watch the turn at 3.83 s and the grab at 9.60 s. |
| `PSS-T11-Turn.mp4` | Side by side at quarter speed from sample 3615 through 3774, with the assisted run’s sound slowed to match. Both sides use the same inputs. The first different picture is at 8.00 s. This clip ends after the star appears. |

Pause the comparison at sample **3675**. Both speeds read **+315.332**, and the stick is centered. On the left Mario is still decelerating on 1509 at X = 1445.739, moving away from the rail. On the right he has already hit 903 then 1038 at nim’s T11 and entered freefall at X = 921.274. Two updates later he lands on 1033. The left run misses the box. The right run needs no further edits.

## A pickup by supplying only speed

On [the closest raw 1038 approach](late-branches.md), short row 590 turns on 1190 → 1042 → 1189 → 1042 → 1189. The last turn is on 3702. At 3704 the controller reaches (1326.428955, −2333.166016, −5713.156250), **+281.646545**, yaw **−13562**. Two neutral updates give five pushes from 1038 alone on 3706.

The [speed test](positive-speed.py) keeps the controller facing and position. Supply +346.046875 or +346.062500 at 3704. The first change costs **64.400330** more speed. Both yield 903 → 1038 on 3706, at +344.046875 and +344.062500 respectively. Both land on 1033 one update later. With the recorded sticks and Z on 3763, the box breaks at 3765, its child appears at 3774 and Mario takes that star at 3880 with inherited A. Both A-up runs land and miss the box. These speeds are successful examples. The grid does not establish a minimum.

## Can the last grounded updates reach those states?

The [reverse check](positive-reverse.py) works backward from each joint target at a completed update, before the next ground poll. Allow ±0.25 on each of X and Z and ±1/32 on speed around the listed centers. The 3674 yaw set covers both assisted positions. The original controller crossings at +8508 and +281.646545 fall outside their respective sets.

| Target | Center X, Z | Speed | Required yaw | Ground quarters checked | Minimum 1177 → 1507 drop |
| --- | --- | ---: | --- | ---: | ---: |
| 3679 | 1294.105224609375, −5689.0205078125 | +315.683746337890625 | −13952 | 9 | 108.38134765625 |
| 3674 | 1220.09, −5667.73 | +316.33 | −14000 … −13985 | 10 | 108.302978515625 |
| 3704 | 1326.428955078125, −5713.15625 | +346.05 | −13562 | 8 | 104.80810546875 |

Every remaining approach crosses a drop over the **100-unit** ground limit. Possible final wall corrections are checked at both radii before movement and during quarters. The surviving simultaneous 1189/1190 candidates require incompatible query heights, including when either face could supply a final-quarter reflection. The 3674 endpoint also needs a separate bound on pushes near the corner.

The [JP and US Rocq proofs](../../docs/rail-1177.md) now establish all three straight ground exclusions and check the heights of the five residual double-contact cases. The **horizontal wall search** remains a conditional Python calculation outside Rocq. It uses the [reverse wall model](../before-1190/reverse.py) and [quarter motion](../exit-1186/prior1630.py). Require uninterrupted first-person deceleration over at least the listed quarters, supported from the start, unit speed loss per update, ordinary final-quarter reflections only, no additional steering, stopped quarters or fallback movement. Use binary32 motion and floor heights on the local static mesh, floor normal Y in [0.97,1], vertex Y ranges intersecting [−2700,−1900], wall query Y in [−2500,−1800] and X,Z in [−8192,8192]. A triangle is tested at most once per query against the common input center. Assume errors at most 0.1 for plane distance and projection and 0.05 per axis for total wall output. Other actions, air, a different direction or speed, and other arrival points remain open.

The [isolated JP tests](positive-drop.py) put a representative rail crossing first in a fresh ground update using the camera history of row 36145. These starts are supplied. All three leave the ground on the first quarter in both A histories. On the third neutral air update they pass over 1033 with **113.574, 113.399 and 121.139** clearance in table order. Centering gives no wall contact through five air updates. B on the third air update lands on 1033 at 37.200 to 38.550, and Z on the fourth lands on 1033 at zero. Simply flying over the drop misses the high-speed contact.

## Can the jump kick connect the two investigations?

The [jump kick and neutral landing](../fast-reset/other-actions.md) restore walking at −373.331055 on one controller line. The [return search](../fast-reset/kick-return.py) used inherited A and tested 371 and 426 representative stick headings on 3607 and 3623. Follow with B and C-up together, aim opposite the facing through 11 kick updates, then center on three landing updates. From qualifying landings, try up to six walking updates in each cardinal direction, tapping C-up on the last one. Use (0, −120) on the next update, then center.

Of 9,599 attempts, 3,393 distinct deceleration starts faster than 345 in magnitude were retained. None produced the pair in the static return model. Only 19 states qualified for the positive-speed heading sweep, with no pair in 1,539 trials. Three JP controller replays illustrate the tradeoff.

| Row | Sample | Speed | Yaw | Miss from the 3679 point |
| ---: | ---: | ---: | ---: | ---: |
| 1163 | 3679 | +316.330475 | +21564 | 1448.149 |
| 309 via 1192 → 1038 | 3689 | +306.222504 | +23410 | 187.669 |
| 307 after 1199 | 3700 | +294.922485 | +14494 | 53.482 |

A second test varies the stick independently for one to four walking updates after the earlier kick, using a fixed random seed. Among 27,721 plans that reached the C-up tap, 6,615 distinct deceleration starts qualified. None produced the neutral pair. The 55 qualifying positive-speed states gave no pair in 4,455 heading trials. Across the two kick batches, no positive state in the comparison window had 1184 as its last turn and no earlier turn on 1191. The closest varied return, row 1713, uses (−20, −114) on 3607, then the kick and three neutral landing updates. Use (−127, 91) on 3622, C-up with (−14, 115) on 3623 and (0, −120) on 3624, then center. JP confirms the 1038 turn and +306.223602 at yaw +23410 on 3689, still 187.570 away.

The [fork follow-up](../fast-reset/fork-kick.md) changed sample 3602 and the attack timing. A controller can turn west on the [road side of 1177](road-west.md) and preserve the correct position. The earlier assisted shortcut through 1194 arrives with enough speed but still needs a different heading. The [longer freefalls](../fast-reset/early-1033.md) can reach 1033 with speed from prepared starts, so the landing direction remains important.

## Search scope and reproduction

The [ground model](../late-1042/search/README.md) starts with the [same eight overlapping batches](late-branches.md#scope-and-reproduction), 102,720 rows. Follow neutral first-person deceleration through 3730, the first drop or unsupported step, or until starting magnitude is below 280. Check pairs before filtering. Compare completed states in X [0,3000], Z [−7400,−4200] without an earlier 1191 turn. For the two assisted scans narrow to X [993,2450], Z [−6400,−5614]. Follow each trial up to seven updates, stopping at the first turn, drop or unsupported step. Count a pair when consecutive 903 then 1034 or 1038 contacts occur in one radius-50 movement query. Airborne with corrected X ≥919 is a screening criterion only.

* **Facing.** Deduplicate by XYZ and speed, requiring at least +306 to start each step. At 42,078 states try 81 headings within ±640 by 16 of the bin aimed at (919, −5600.3). In 3,408,318 trials and 6,487,804 updates there were 356 pairs, 283 airborne with X ≥919. These came from 84 positions, all at 3674 after 1184 with original yaw +8508. Of those 283, 202 used 1034 and 81 used 1038.
* **Speed.** Deduplicate by XYZ and yaw for positive speed and yaw in [−16384,−11000]. At 3,506 states try +306 through +354 by 1/64. In 10,773,938 trials there were 36,354 pairs. Just two were airborne with X ≥919. Both were tested through pickup above.

Use the [guide variables](../../docs/guide.md) from the workspace root. The reverse calculation and the isolated drop test also use the local surface dump.

```powershell
$study = "$pss/instrumentation/bypass-1192"
$out = "build/pss-tyler/positive-join"
New-Item -ItemType Directory -Force $out
& $python -B "$study/positive-arrivals.py" $movie
& $python -B "$study/positive-join.py" $movie --sweep
& $python -B "$study/positive-controls.py" $movie
& $python -B "$study/positive-speed.py" $movie
& $python -B "$study/positive-reverse.py"
& $python -B "$study/positive-drop.py" $movie
& $python -B "$pss/instrumentation/fast-reset/kick-return.py" $movie --out "$out/kicks" --varied "$out/varied"
```

In Ubuntu-24.04 use the same inputs and working directory as the [earlier turn screen](late-branches.md#scope-and-reproduction).

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/positive-join.cpp" -o build/pss-tyler/positive-join/screen
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=4 ../positive-join/screen ../air1044/starts ../angled-downhill/gen.starts \
    ../angled-downhill/all.starts ../charge-downhill/combined ../downhill/triple \
    ../downhill/walk ../before1190/variants ../late-branches/short
OMP_NUM_THREADS=4 ../positive-join/screen ../positive-join/kicks
OMP_NUM_THREADS=4 ../positive-join/screen ../positive-join/varied
```

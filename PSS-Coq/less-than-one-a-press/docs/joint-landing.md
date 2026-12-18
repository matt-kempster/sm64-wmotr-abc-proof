# Choosing the landing and the C-up walk together

**The controller reaches a usable position on 1189. The missing pieces are speed and facing.** With the stick choices below Mario turns on 1189 at sample 3690. Keeping that exact position, a separate prepared test changes only his signed speed and facing. With inherited A this takes him through nim’s T11 and collects the box star. The unmodified controller route misses.

Kieran developed the reference recordings. The JP replays start with a prepared castle approach, use the ordinary window warp and follow the movie through sample 3584, including the charge on floor 982. In the controller tests every subsequent change comes from the pad. A stays held from before entry (0.5×) or stays up (0×). Samples count completed updates.

## Reproduce the position using only inputs in PSS

| Samples | Raw stick | Additional buttons |
| --- | --- | --- |
| 3585–3598 | (−62, −127) | None |
| 3599 | (−18, −128) | None |
| 3600–3601 | (0, −117) | None |
| 3602 | (−17, −118) | None |
| 3603 | (−113, +41) | None |
| 3604–3606 | (+7, 0) | None |
| 3607 | (+22, −85) | C-up |
| 3608 | (0, −120) | None |
| 3609–3690 | (0, 0) | None |

The last airborne stick sets the touchdown. Three [neutral landing updates](neutral-position.md) preserve the signed speed. The C-up walk moves Mario sideways before the rear wall resets yaw to 0. The ensuing ordinary turns are

**1135 → 1007 → 1204 → 1015 → 1200 → 1018 → 1199 → 1026 → 1196 → 1031 → 1184 → 1034 → 1189**.

On 3690, both A histories give **X 1889.3065185546875, Y −2253.903564453125, Z −5819.15185546875** on floor 1507. X is one binary32 step (0.0001220703125) west of the [earlier 6249 exit](../instrumentation/bypass-1192/road-west.md). Y and Z match. The speed is 0.024170 higher than on 6249.

## Which changes are necessary at this position?

The [prepared comparison](../instrumentation/fast-reset/joint_finish.py) starts at the above controller position. It keeps the camera and all other state, uses four centered updates, then reuses the 6249 finish inputs. Only the first row is controller-only.

| Change after 3690 | Speed | Facing | Result with inherited A |
| --- | ---: | ---: | --- |
| None | +297.581299 | −5792 | Misses T11 |
| Speed only | +312.692139 | −5792 | Misses T11 |
| Facing only | +297.581299 | −14033 | Misses T11 |
| Both | +312.692139 | −14033 | T11 on 3694, lands on 1033 on 3696, breaks box on 3755, child spawns on 3764, collects it on 3867 |

For each A history, test all **330 binary32 speeds** from +312.68994140625 through +312.699981689453125 at yaw −14033. On exactly **62 consecutive values** from +312.692138671875 through +312.694000244140625, the fourth update pushes against 903 then 1034 and goes airborne. All 62 land on 1033. The inherited-A branch collects the correct child on all 62. The A-up branch misses the box on all 62. The one-step position difference from 6249 adds three working speeds at the low end. This is a local interval for this position, timing and facing. Other finishes can require different speeds.

At the low end, Mario needs **15.11083984375 more speed and a yaw change of −8241 units (−45.269°)** relative to this controller exit. The [yaw calculator](yaw-costs.py) explains why refining position alone has limited value here. Starting from yaw 0, the 13 ordinary reflections end at −5792. Each maps facing `h` to `2 × normal − h` modulo 65536. That reverses the sign of any intervening angle change and preserves its magnitude. Changing position with the same turns cannot fix the yaw. Even four ordinary walk adjustments of at most 2048 each fall 49 short. The whole sine bin −14048…−14033 needs at least as much correction. The calculator also finds no single sign-preserving ordinary slide adjustment to that bin at any of the 14 placements. These are fixed-order calculations, outside Rocq.

## Gameplay comparison at 3690

The local recordings use the JP ROM in Mupen64Plus with level select for entry and A already held. The [reference replay and capture check](../instrumentation/fast-reset/joint_record.py) use the ordinary castle window warp for the simulation. From the first controlled sample (34), the emulator matches its action, signed speed, XYZ, floor height and facing on all 3764 unmodified samples and all 3950 prepared samples. The two captures have identical pictures across the recorded overlap from 3540 to 3690. The first different picture is 3691. Both branches use the same stick and button sequence, including the Z press on 3753.

| Sample | Controller only | Prepared after 3690 |
| ---: | --- | --- |
| 3694 | Turns on 1045 | Freefall at T11 after 903 → 1034 |
| 3696–3697 | Still decelerating | Lands on 1033, then airborne butt slide |
| 3710 | Leaves the slide in freefall | Steers in the airborne butt slide |
| 3741–3742 | Hits wall 763 and enters backward air knockback | Still moving toward the box |
| 3753–3755 | Knockback continues despite Z | Ground pound breaks the box |
| 3797 | Fades out with zero stars | Waiting for the box star |
| 3867 | Already out of the course | Star count increases from zero to one |

The full recording includes the 1334 completed freefall and landing cycles starting at 916. The release reaches −401.120728 at 3584. The 3607 C-up walk leaves −380.581299 before yaw resets to zero on 3608. In the 2m21s recording, the release starts near 1m59s, the prepared departure at 2m03s, and the unmodified replay at 2m13s. The separate 47-second slow comparison splits at 22 seconds. The local files are `PSS-3690-gameplay.mp4` and `PSS-3690-slow-comparison.mp4` in `build/pss-tyler/joint-film` under the workspace root.

## Other controller results

| Approach | 3603 | 3607 with C-up | Turn and sample | Speed | Facing |
| --- | --- | --- | --- | ---: | ---: |
| Original unobstructed landing | (−71, −128) | (8, −25) | 1135 on 3638 | +340.439545 | +15514 |
| Same run | same | same | 1188 on 3673 | +305.439545 | −4196 |
| Adjusted approach (1, −56) | (−60, 104) | (−13, 125) | 1188 on 3672 | +311.809967 | −4196 |
| fast44 | (−64, 16) | (−20, −120) | 1189 on 3689 | +300.315094 | −5792 |
| Adjusted approach (0, −42) | (−77, 92) | (−11, 122) | 1189 on 3680 | −307.537079 | +29392 |

On the original approach this gains **1.5** at 1135 over +338.939545. The short return via 1008 → 1200 → 1194 hits 1188. No tested projection of that approach turned on 1189, although 338,296 touched it. The faster positive 1189 result improves the [earlier fast return](../instrumentation/fast-reset/fast-join.md) by only 0.000153. It exits at X 1864.302124, Z −5861.510254, away from the tested pickup point. The negative 1189 result takes a shorter path via 1019 and 1199 but exits at X 2026.606934, Z −5586.561523 with travel heading −3376.

**Changing one unit of stick X can replace several walls.** On fast44, keep (−64, 16) on 3603 and change (−20, −120) to (−19, −120) on 3607. Both reach 782 on 3614 with Z 3827.649658, speed −375.315094 and yaw 0. X changes from −5923 to −5920.604004. After 1015 the second path takes 1201 → 1022 → 1184 → 1186 instead of the long return through 1200 to 1189. A second pair uses (16, 53) on 3603. C-up (13, −53) reaches 1041 at +305.438477 and yaw +14824. C-up (14, −53) reaches 1189 at +298.438477. Both splits replay with either A history.

**Delaying C-up** gives a faster touch. Use fast44 through 3602, (−27, 127) on 3603, (7, 0) three times, then (−14, −127) on 3607–3614 with C-up only on 3614. Use (0, −120) once and center afterward. After 1136 → 1009 → 1200 → 1193, Mario touches 1189 at X 1877.914551, Z −5838.450684, −308.184448 on 3679. Facing −24158 differs from the normal −10825 by 13333, inside the ordinary glancing range 10922…21845. He keeps going without reflecting. A separate −308.976562 turn on 1190 crosses X 993 near Z −5926.256 by linear interpolation, about 312 units too far uphill.

**Next test.** Change the approach before 1193 or replace that turn. For the demonstrated departure yaw, an ordinary turn on 1189 needs incoming facing −7617 at negative speed. The delayed line needs both an earlier direction change and more speed to reproduce this finish. A change of wall order can address the yaw gap even when the rear wall forces yaw 0.

## Changing the approach to 1193

**Mario can skip 1193 via 1192.** He can also keep 1193 and retain more than 314 speed on the next turn, but that turn is on 1188. None of the controller examples launches from T11. The comparison uses Kieran’s opening and nim’s T11. The [JP replays](../instrumentation/fast-reset/west1193.py) start from the normal window warp after the prepared castle approach. Inherited A and A up give the same results here.

Use fast44 through 3602, the listed stick on 3603 and center on 3604–3606. From 3607, W means (−128, 0) and E means (+127, 0). Press C-up with the last walk only. Use (0, −120) once and center thereafter. The first four return via 1136 → 1009 → 1200.

| Stick at 3603 | Walks | Departure after 1200 | Later result |
| --- | --- | --- | --- |
| (−30, −128) | WWWWW | 1193 at −320.383942 on 3670 | 1188 at +314.383942 and −4196 on 3676 |
| (−45, −25) | WWWWEE | 1192 at −317.200409 on 3672 | 1037 at +312.200409 and +15626 on 3677, then 1188 |
| (−118, +112) | WWWWEE | 1192 at −315.985321 on 3672 | 1038 at +311.985321, then 1190 at −308.985321 and +20476 on 3679 |
| (+34, +61) | WWEWEWWW | 1193 at −312.241272 on 3675 | Glances off 1189 at −308.241272 on 3679 |

On the 1193 route the ordinary turns from yaw 0 give +15514, +1532, +21564 and −24158. Incidence on 1189 is 13333. Escaping the glancing range takes at least 2412 yaw units, exceeding one ordinary walking adjustment of 2048. Reproducing the demonstrated −14033 exit needs incoming −7617. At negative speed this would carry Mario east and uphill. From 1193 he is still uphill of the entire 1189 triangle and has to travel downhill to reach it. In particular, from Z −6693.217 on the first example a straight move at −7617 decreases Z, while the projection of 1189 starts at Z −6267. Keeping that heading from 1193 cannot work without additional displacements. An intervening change of direction or a different approach is needed.

### Separate tests with one supplied facing

The [calculator](../instrumentation/fast-reset/west1193.cpp) tried all 65,536 facings once at each of 65 controller positions, keeping speed. The positions span the update before the 1200 turn through the endpoint shown for each example. It follows up to 24 updates while starting magnitude is at least 306, stopping at a drop or unsupported step. Among 4,259,840 trials there were 129,349 westward downhill positive 1189 turns at +306 or above. Only 32 fell in the desired 16-unit yaw bin. No T11 pair appeared.

JP confirms two ways to obtain the exact −14033 exit by supplying −7617 for one update. On the first example, supply it after 3675. Mario leaves 1189 at +314.383942, X 1946.409, Z −5722.419. He is 112.330 units from the working exit and turns on 1037 on 3679. On the fourth example, supply it after 3679. He leaves at +307.241272, X 1831.633, Z −5916.853 and turns on 1034 on 3684. Neither produces the pair.

### Matching the speed on the wrong wall

The controller can produce **+312.6922607421875**, one binary32 step above the low end of the working speed interval at the 3690 position. Use **(−62, −35)** on 3603 and **WWWWEE** as above, with C-up on 3612. The route turns on 1136, 1009, 1200 and 1193. At sample 3676 it reaches X 1953.435547, Z −5642.047363 at −313.692261 and yaw −24158.

| After 3676 | Turn on 3677 | Speed | Facing | X | Z |
| --- | --- | ---: | ---: | ---: | ---: |
| Controller only | 1188 | +312.692261 | −4196 | 2072.191 | −5407.509 |
| Supply yaw −7617 | 1189 | +312.692261 | −14033 | 1936.054 | −5739.961 |
| Supply yaw −7616 | 1189 | +312.692261 | −14034 | 1935.824 | −5740.351 |

Both supplied cases turn on 1037 on 3680. The exact-heading exit is 46.747 units east and 79.190 units downhill of the successful 3690 position, a gap of **91.959**. The 3690 speed interval is position-specific. The next target is a different approach to 1200 that changes the departure angle toward 1193, or avoids that turn. Repeating the same ordinary wall order from yaw 0 cannot repair the heading.

### Search limits and reproduction

The walk screen starts with 16,325 fast44 landing representatives from the [joint search](#search-limits-and-checks). It projects four through nine walks on 735 with ±2048 turns, X within [−7200, −5690], cumulative yaw offsets within [−12288, +6144] and final X below −6200. The projection assumes full turns, flat motion and the yaw reset. It follows 4,242,334 walks to a drop, unsupported step, speed magnitude below 286 or sample 3705. It records 436,587 transitions from 1200 to 1193 and 435,416 to 1192. The latter split into 77,517 next turns on 1037 and 357,899 on 1038. There was no modeled T11 pair on the original runs.

For ordinary returns via 1200 and 1193 at −24158, a separate check supplied −7617 or −7616 at magnitude ≥307 before the next step. These represent the two incoming sine bins that can produce the desired 16 outgoing yaws on 1189. Each gave 437,683 immediate 1189 turns. None gave the pair in up to four further steps before another turn or unsupported step. The closest result at speed ≥312.692138671875 was the −7616 case above. A slower example, (31, 76) on 3603 then EWWWWWEEE, reaches 1188 at +306.000153 on 3681 via 1136 → 1008 → 1200 → 1193. Supplying −7616 after 3680 gives 1189 instead at X 1909.855, Z −5784.342 and the same speed.

All six controller lines were replayed under both A histories. For each history 184 of 1620 movement alternatives changed motion. All 1260 alternatives starting from one update before 1200 or later left the tested motion unchanged. None produced the pair through eight samples after the respective endpoint. These are bounded checks outside Rocq.

In PowerShell with the variables below, run `& $python -B "$study/west1193.py" $movie --menu --states build/pss-tyler/joint3603/west.rows`. After generating the fast44 table as below, compile `west1193.cpp` with the same flags as `joint3603.cpp`, naming the executable `west1193`. From the same corner-study directory run `$d/west1193 < $d/fast.starts` for the walk and two-heading screens and `$d/west1193 angles < $d/west.rows` for the 65-position screen.

## Search limits and checks

The [original](../instrumentation/fast-reset/joint3603.py) and [fast44](../instrumentation/fast-reset/joint_fast.py) searches each run all 65,536 raw 3603 sticks in JP with A inherited. For the original, group by XYZ, speed, camera yaw and floor after three (7, 0) polls. For fast44, group by XYZ, speed, X velocity and camera yaw at touchdown and follow each representative through three centered polls. Both give 16,325 rows. The adjusted approach (n, k) uses (k, −127) for 14 − n polls from 3585, then n polls of (0, 127), then follows the table from 3599 until choosing the air stick. Try n = 0…4 and k = −20…−84 by twos with 72 air directions. Keep 6336 distinct eligible rows. The above pickup position uses (0, −62).

The [calculator](../instrumentation/fast-reset/joint3603.cpp) takes 7784 non-neutral stick angles, adds the camera angle, clamps the walk change to ±2048 and keeps one representative per 16-unit sine bin per row. It projects the flat walk on 1795 with speed +1.1 relative to the negative landing speed and four rounded quarter steps along X, then assumes Z 6475 and the rear-wall yaw reset. The [static ground model](../instrumentation/late-1042/search/README.md) follows 3608–3707 at most, stopping at an unsupported step, drop or starting speed magnitude below 270. The three searches cover 3,850,809 + 3,854,019 + 1,495,510 = **9,200,338** combinations. The fast44 and adjusted sets give 1,767,223 and 315,150 positive 1189 turns respectively. None reaches +306 or comes closer than 8241 yaw units to −14033. No projected T11 pair appeared.

For 23 selected input schedules replayed with both A histories, all **92 endpoint checks** matched, including the associated walk X and yaw. Checks compare positions and speeds to within 0.00001 and verify the turning wall when applicable. No controller replay in this sample triggered the T11 pair, box, child or collection through 3740 or earlier area exit. The model groups observations, omits other state and assumes ordinary ground motion. It cannot exclude other action changes, timings, controller histories or T11 approaches.

* The [movement alternatives](../instrumentation/fast-reset/controller_transitions.py) include neutral thresholds, jump kick or punch, braking, slide steering, rollout and camera timing. Testing 30 alternatives on 16 original and 19 fast44 samples under both A histories gave 2100 trials. None reached the pair or a positive 1189 touch at +306 or higher.
* The [delay search](../instrumentation/fast-reset/joint_delay.py) tests 8400 schedules per approach, delaying C-up by 4–8 polls. Grouping by XYZ, speed and yaw after the initial return and requiring X ≤ −6250 and speed ≤ −300 retains 862 original and 968 fast44 cases. Respectively 825 and 11 report 1189 as the wall. None reverses on 1189. Of 720 movement alternatives on three example runs under both histories, all 180 at C-up changed motion. None of the 540 around the late contact changed motion over seven updates.

## Reproduce

From the workspace root with the existing JP runtime and local movie, run the small controller replays, the separate prepared finish and the yaw check.

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$pss = "$fork/PSS-Coq/less-than-one-a-press"
$study = "$pss/instrumentation/fast-reset"
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/joint3603.py" $movie
& $python -B "$study/joint_fast.py" $movie
& $python -B "$study/joint_delay.py" $movie --sweep
& $python -B "$study/joint_finish.py" $movie
python -B "$pss/docs/yaw-costs.py" --check --start 0 --target -14033 --bin --walls 1135 1007 1204 1015 1200 1018 1199 1026 1196 1031 1184 1034 1189
```

To repeat the larger search, generate controller tables in PowerShell.

```powershell
& $python -B "$study/joint3603.py" $movie --dump
& $python -B "$study/joint_fast.py" $movie --scan build/pss-tyler/joint3603/fast.starts
```

In Ubuntu-24.04 from the workspace root with the existing [local surfaces](../instrumentation/late-1042/search/README.md#local-inputs), use each input table with its corresponding stick order.

```bash
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$study/joint3603.cpp" -o build/pss-tyler/joint3603/screen
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=4
d=../joint3603
$d/screen $d/landings $d/angles > $d/scores
$d/screen $d/fast.starts $d/fast.angles > $d/scores_fast
$d/screen $d/extra $d/angles > $d/scores_extra
```

Back in PowerShell at the workspace root, run the JP comparisons.

```powershell
& $python -B "$study/joint3603.py" $movie --check --menu
```

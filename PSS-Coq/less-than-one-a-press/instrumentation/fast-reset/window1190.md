# Skipping 1014 and testing a 49-movement return

**The half-press route is still open.** On one controller run Mario reaches the exact position and floor of a working 1041 exit. On another he has the right speed magnitude at the right time. The second run still goes the wrong way. The [JP replays](window1190.py) demonstrate the continuation from four earlier points, including one with a 1045 push, and another approach from 1048. Each pickup uses a supplied state once.

nim identified T11. Kieran made the reference recordings. The controller prefixes use the ordinary castle window warp after a prepared castle approach, Kieran’s opening and the floor 982 charge. The two input histories hold A across entry or leave it up throughout. Neither presses A in PSS. The check tracks the box at X −6385, Z 5770, its own spawned child and Mario using that child in action 0x1904. The nine successful prepared runs with inherited A all miss the box when repeated with A up. This does not exclude other 0× inputs.

## The exact controller point on 1041

The [close approach](join1041.md) avoids 1014 and reaches **(1353.286499, −2261.866699, −5177.038574)** on 1516 at sample 3721. It is 0.0366 XZ units from the older [geometric comparison](../bypass-1192/alternate1194.md#using-1041-instead). Its actual speed is −265.049225 and yaw −12184. The old −315.692230 and −7617 reach almost the right position on 1189 but miss the overlap here. The faster −315.783966 also misses.

[Scanning speeds](close1041.cpp) finds 65 consecutive binary32 values of the magnitude from 315.697174072265625 to 315.699127197265625 at yaw −7617. These pass the modeled pair, drop and X ≥ 919 tests. The scan covers [315,317] at selected angles from −7792 through −7472. It checks the ends of the table bins within this interval and −7602. It does not check collection for every value.

**Supply only −315.69781494140625 and yaw −7617 at this controller position.** This adds 50.648590 magnitude and changes facing by 4567 units (25.09°). Neither change alone achieves the pair in the next seven movements. Together they give the following JP continuation.

| Sample | Event | Speed | Facing |
| ---: | --- | ---: | ---: |
| 3721 | 1041, position unchanged | −315.697815 | −7617 |
| 3724 | 1189 after pushes on both triangles | +312.697815 | −14033 |
| 3728 | 903 → 1034, airborne | +308.697815 | −14033 |
| 3789 / 3798 / 3901 | Box breaks / child spawns / pickup | | |

The [broader controller screen](join1041.md#scope-and-reproduction) found 127 negative turns on 1041 or 1045 with 1189 as the next turn within seven movements, avoiding 1014 through the inner turn. All took four movements and the best exit was +251.883850. The demonstrated transfer takes three.

## One movement earlier, including 1045

Use [fast44](../air-1044/starts.py) through 3606 with **(−58, −117) on 3602** in place of (−17, −118). Then use C-up with (−128, −128), (0, −120) and center. This single stick change gives −376.697815 at 3614 on the chute. It puts the fractional part of the speed inside the small interval above. The run skips 1014. It still turns on 1184 at **(98.062073, −6732.284180)** in XZ, +321.697815 at yaw +8508 on 3669.

| Sample | Actual controller position X, Z | Speed | Facing |
| ---: | --- | ---: | ---: |
| 3674 | 1226.184082, −5668.077148 | +316.697815 | +8508 |
| 3675 | 1452.082031, −5454.977539 | +315.697815 | +8508 |
| 3678 | 2131.329102, −4814.213867 | +312.697815 | +8508 |

On **3674**, keep the signed speed, camera and deceleration action. Supply yaw **−20407** and any one of the following positions with its floor and height. These are separate tests. Each lands on the exact 3721 comparison coordinates one movement later and exits 1041 at −315.697815 and yaw −7617. The 1045 contact is a push in the same movement as the 1041 turn. A turn on 1045 alone remains open.

| X | Y | Z | Floor | First → last push |
| ---: | ---: | ---: | ---: | --- |
| 1620 | −2235.35400 | −5054.004883 | 1512 | 1041 |
| 1490 | −2235.38696 | −5024.179688 | 1514 | 1041 → 1041 |
| 1450 | −2234.62378 | −5014.978516 | 1514 | 1041 → 1041 |
| 1410 | −2234.00977 | −5005.726074 | 1514 | 1045 → 1041 |

The pickup then uses 1189 on 3678 and T11 on 3682. The box breaks at 3743, the child appears at 3752 and Mario collects it at 3855. A different camera at the earlier samples calls for different flight sticks. The numbers above are rounded for display. The script contains the exact inputs.

## An alternative from 1048

With the original 3602 stick, the fast run crosses at −376.783966 on 3614. Supply position **(2225, −1966.57239, −2983.44141)** on 1583 and yaw −24714 on 3664, keeping **+326.783966**. The last push giving each sign change is shown below.

| Sample | Turn | X | Z | Speed | Facing |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3668 | 1048 | 1499.701 | −3907.020 | −322.784 | −7932 |
| 3672 | 1187 | 2200.137 | −4811.711 | +318.784 | −20422 |
| 3675 | 1041 | 1353.751 | −5175.031 | −315.784 | −7602 |
| 3678 | 1189 | 1889.589 | −5818.674 | +312.784 | −14048 |
| 3682 | 903 → 1034 | 921.357 | −5599.145 | +308.784 | −14048 |

The 3672 movement also pushes 1186. A separate preparation at sample 3671, **(2010, −2166.743164, −4588.546875)** on 1621, −319.783966 and −7932, goes to 1187 without needing that approach. This later preparation reverses the actual speed sign. Keeping positive speed and adding half a turn to facing gives the same positions through the drop but misses with the tested flight inputs. Both successful variants collect at 3855.

## Would saving 25 movements solve it?

Count the chute crossing itself as movement one. During uninterrupted deceleration with unit losses, movement 49 leaves the crossing magnitude minus 48. The [original walk](lip-turns.md#a-second-position-with-a-verified-pickup) reaches its second positive 1190 turn in 74 movements.

| Chute magnitude | Magnitude after 49 movements | Compared with the demonstrated +328.399414 |
| ---: | ---: | ---: |
| 359.683533, original walk | 311.683533 | 16.715881 short |
| 360.783844, [quicker walk](short1190.md) | 312.783844 | 15.615570 short |
| 376.783966, fast sidestep | 328.783966 | 0.384552 above |

The quicker walk really turns on 1190 in **62 movements at +299.783844**, yaw −6902. This is twelve earlier than the old endpoint, but the first turn needs another 5882 yaw units to face −12784. The two round trips through 1042 still leave it at −13786 on movement 74. In [188,186 overlapping starts](short1190.md) no earlier positive turn on 1190 or 1189 came within both 100 horizontal units and 1024 yaw units of the comparison. Those cutoffs are search choices.

**Even the fast speed misses at the old point.** At X 1826.552490, Z −5925.459473 on 1507 and yaw −12784 the actual +328.783966 produces 1038 twice. Moving just **1.284387** in XZ along the offset to **(1827.205566, −2260.227783, −5924.353516)** and keeping that speed and yaw works. At 3662 the controller itself is at (−1145.128906, −5408.355469) in XZ, yaw +18402, still **3016.791** away. The small shift is between two supplied starts.

[The direct screen](window1190.cpp) found no pair at the old point for any of the seven exact speeds on movements 43–49 using one facing in each of 4096 table bins and at most five updates before a turn or drop. At that point, scanning all 262,145 binary32 speeds from 327 to 335 for each of 23 bins from −12960 through −12608 gives the following airborne pairs with corrected X ≥ 919. The −12800 bin has another 1830 airborne pairs, all below that X threshold. This geometry filter stops before the pickup.

| Bin start | Count | Lowest | Highest |
| ---: | ---: | ---: | ---: |
| −12784 | 4231 | 328.399261 | 328.528351 |
| −12768 | 1983 | 328.579834 | 328.640320 |

## A prepared 49-movement finish via 1042

An earlier alternative leaves the actual **−337.783966** unchanged on sample 3653. Supply **(1004.21655, −2249.08521, −5513.47998)** on floor 1023 and yaw −12307. This is movement 40. The prior 39 movements did not get there.

| Movement | Sample | Event | Speed | Facing |
| ---: | ---: | --- | ---: | ---: |
| 43 | 3656 | 1189 | +334.783966 | −9343 |
| 46 | 3659 | 1042 | −331.783966 | −8865 |
| 49 | 3662 | 1190 at X 1828.115112, Z −5922.812988 | +328.783966 | −12785 |
| 52 | 3665 | 903 → 1038, airborne | +325.783966 | −12785 |
| 54 | 3667 | Land on 1033 | | |

Both 1190 preparations break the box at 3725, spawn its child at 3734 and collect it at 3840. The [earlier 1042 interval check](../direct-1042/refined.md#scope-of-the-interval-check) requires the lower edge and distance band of **1034**. The new +325.783966 launch uses **1038**. The older +329.102448 pickup still gives a comparison for 1034.

## Where the fast line must change

[Lip1189.v](../../proofs/Lip1189.v) extends the existing [transport proof](../../docs/transport-1042.md). The audited statements are conditional. Speeds are magnitudes. Each movement covers at most its speed plus an allowance, and successive magnitudes decrease by at least one. The excess is the sum of those nonnegative allowances. A required excess of 88 means even spending the full speed budget horizontally still leaves more than 88 units to explain, for example through extra displacement from wall pushes. The proof establishes no universal upper bound on those pushes.

For the 1023 preparation, assume the [nine road cuts](../../proofs/Transport1042.v) in order, count the entire chute crossing and allow up to 376.784 there. The following independent lower bounds hold on both generated maps. They round the target down and grant the entire horizontal allowance to progress.

| Movement | X at least | Z at least | Final magnitude at least | Excess must exceed |
| ---: | ---: | ---: | ---: | ---: |
| 40 | 1004 | −5514 | 337.7 | 256 |
| 41 | 1309 | −5639 | 336.7 | 190 |
| 42 | 1615 | −5765 | 335.7 | 125 |
| 43 | 1866 | −5858 | 334.7 | 15 |

The remaining-distance results use the straight chord between positions, no cuts. Here the first movement is the next one after the indicated sample. The proof uses inequalities on the coordinate differences. Applying them to these measurements is a separate comparison with the JP logs.

| From → target | Maximum first speed | Minimum final speed | Movements at most | Excess must exceed |
| --- | ---: | ---: | ---: | ---: |
| Original 3652 on 1007 → old or shifted 1190 | 337.784 | 328.7 | 10 | 93 |
| Original 3665 on 1026 → 3671 at X 2010 before 1187 | 324.784 | 319.7 | 6 | 551 |
| Changed 3669 on 1184 → exact 1041 position | 320.698 | 315.69 | 6 | 88 |
| Changed 3669 on 1184 → any of the four earlier starts | 320.698 | 316.69 | 5 | 535 |
| Changed 3674 → exact 1041 position | 315.698 | 315.69 | 1 | 191 |

For example, the changed 1184 exit lies 1998.594 XZ units from the desired 1041 point. Six ideal movements under the rounded cap cover only 1909.188. An ordinary change of yaw there cannot make up the difference by itself. The earlier 1041 preparation and the actual 1184 turn are on different trajectories.

The [single change of facing test](pivot.cpp) gives the original −376.783966 line every integer yaw once at each of samples 3614–3684. It keeps decelerating through incoming magnitudes of at least 306 and stops on a 1014 contact or unsupported transition. Of 4,653,056 trials, 6,514 turns on 1041 or 1045 lead to a positive 1189 or 1190 turn in at most three movements. All use the change on 3676–3678, and the fastest of these exits has only +309.783966. No trial gives a positive-speed airborne pair with corrected X ≥ 919. This grants a steering change that the locked action has not demonstrated. Separately, with no change of facing, all 841,788 rear X values in the [straight reset intervals](fast-join.md#scope) miss a negative turn on 1041 or 1045 and a positive turn on 1189 or 1190 under the same stopping conditions.

**Next controller target.** Change the route before 1184, preferably before the 1026 turn through 1201, to arrive from the upper road moving toward decreasing X and Z on 1512 or 1514. Target +316.697815 at yaw −20407, or work back from the 1048 alternative. For the much tighter 49-movement line, change the approach before 1007 or find extra displacement. The tests do not exhaust actions, earlier turns or other T11 pickups.

**[Follow-up before 1184](before1184.md).** The inputs now reach 1201 at +329.776733. Two supplied directions suffice to collect. Ordinary reflections from yaw zero cannot match both movement bins of the four old approaches. The even-yaw line still needs a change of direction at a glancing 1041 contact.

## Reproduction

Use the [guide variables](../../docs/guide.md) and existing JP replay environment from the workspace root. No recording or game asset is included.

```powershell
& $python -B "$pss/instrumentation/fast-reset/window1190.py" $movie
```

For the static searches use the existing [surface dump](../late-1042/search/README.md) in Ubuntu-24.04. The searches use the uninterrupted ground model. A pair is 903 immediately followed by 1034 or 1038 in an upper movement query. The corrected-X cutoff is a search filter. A point on a plane offset alone does not prove a valid wall hit.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/window1190
mkdir -p "$out"
for name in window1190 inner-time back1041 prior1190 one-earlier pivot close1041
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
        "$study/$name.cpp" -o "$out/$name"
done
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=3
../window1190/close1041
../window1190/pivot
../window1190/pivot reset
../window1190/window1190
for w in 1041 1045 1042
do
    ../window1190/inner-time "$w"
done
../window1190/back1041
../window1190/back1041 2010 -4588.546875 312.783966 -14048
../window1190/prior1190 1041
../window1190/prior1190 1042
../window1190/one-earlier
../window1190/one-earlier 1004.21655 -5513.47998 -337.783966 -12307 3 1042
../window1190/one-earlier 2225 -2983.44141 326.783966 -24714 4 1041
```

[inner-time](inner-time.cpp) scans three movements to the outer turn for timings 43–68. Offset points giving candidate launches occurred for 1041 and 1045 at 43–45 and 61–65, and for 1042 at 43–49. The two 1041/1045 triangles have almost the same plane. [back1041](back1041.cpp) starts before the outer predecessor, reversing the reflection formula. The 1187/1188 group gave 25 filtered candidates and the 1186/1185 group gave 103 in 2,285,010 trials combined. Their inner turn was on 1041. [prior1190](prior1190.cpp) and [one-earlier](one-earlier.cpp) continue the search one turn earlier at a time. Use the JP tests to distinguish a launch from collection.

The full build and assumption audit ran from the project in Ubuntu.

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
    PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.LipTurns lip_turns_checked \
    PSS.Proofs.Lip1189 lip1189_checked
```

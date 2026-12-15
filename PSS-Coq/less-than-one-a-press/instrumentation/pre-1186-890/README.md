# From floor 982 to the 890 approaches before 1186

**Open from normal PSS entry.** Twelve controller runs reach positions on the 1044 wall where changing only signed speed and facing once gives five distinct, exact members of the [890-point set](../skip-1008/README.md#a-nearby-finish-that-really-comes-off-1186). All twelve assisted continuations collect with inherited A. None of the unmodified runs enters the set. nim found T11 and Kieran made the reference recordings.

## Reaching the correct position on 1044

Use the [982 charge](../east-charge/README.md) through sample 3584 and [fast42](../into-1042/inputs.csv) from 3585 through 3627. For `join01`, replace the sticks at 3602 and 3603 with (9, −28) and (25, 107). Use C-up with (−29, −80) at 3626. Center the stick after 3627 and retain the A history. The other eleven [input pairs](joins.csv) use the same C-up change. These are independent routes. Samples count completed movie inputs.

The fastest of these twelve leaves the chute at −357.559570, yaw −6216. It approaches 1044 from 1187. The 3699 update pushes on 1049 and 1044 three times each, ending at **(1478.744629, −2145.845947, −4384.119141)**. This is a usable position. Its velocity is (+217.084, +185.523) in X/Z, going toward increasing Z. The successful 1044 exit needs decreasing Z.

| Test at sample 3699 on join01 | Result |
| --- | --- |
| Controller, −285.559570 and yaw −23756 | At 3701 X/Z = (1906.751, −4018.340). Turns on 1183 then 1050. |
| Supply only −322.211304 | Reaches the requested speed two updates later, still facing −23756. Turns on 1183. |
| Supply only yaw −11646 | Turns on 1186 at 3702, 1041 at 3706 and 1189 at 3709. One update late at 1189. No T11 pair by 3712. |
| Supply both fields once | Exact target on 3701. Turns at 3702, 3705 and 3708. T11 at 3712. Box-star pickup at 3885 with A inherited. |

The missing change at 1044 is **36.651733 more speed magnitude and 12110 yaw units (66.52°)**. No test supplies a position, floor, camera or action at that join. The two-field test is assisted. A controller solution must produce both fields together.

| Successful assisted checkpoint | Speed | Facing |
| --- | ---: | ---: |
| 1044 departure, sample 3699 | −322.211304 | −11646 |
| Before 1186, sample 3701 | −320.211304 | −11646 |
| 1186 departure | +319.211304 | −20470 |
| 1041 departure | −316.211304 | −7554 |
| 1189 departure | +313.211304 | −14096 |
| 903/1034 pair in freefall | +309.211304 | −14096 |

The original target fixes X = 2050.531982421875, Y = −2175.08544921875 and Z from −4663.54296875 to −4663.10888671875 inclusive. The five exact Z values obtained after supplying motion at 1044 are −4663.19580078125, −4663.19482421875, −4663.19287109375, −4663.1923828125 and −4663.19189453125.

## Other controller tests

The [JP replay](verify.py) starts at the normal PSS spawn after the prepared castle approach. It checks every input for a new A press. A up and A inherited match over 2,000 controller samples across 16 routes on action, XYZ, velocity, signed speed, yaw, floor and logged wall contacts. The [observations](observations.csv) include the 1044 positions for all twelve joins, detailed results for join01 and the four routes below. Trial labels separate controller and supplied fields.

| Route | Sample | Controller result |
| --- | ---: | --- |
| coast | 3670 | Exact **−320.211304** at yaw −24158 after 1193. X/Z = (831.301, −6693.496), 2367.960 units from the strip, moving toward positive Z. |
| dash | 3670 | **+320.211304**, yaw 8508. At 3678, immediately before 1186, +312.211304 and yaw 8508. Goes to 1048. |
| wide | 3705 | No 1008 or 1009 push. X/Z = (2182.642, −4667.232), −283.599609, yaw −29084. |
| near | 3711 | X/Z = (2012.406, −4661.926), 38.144 units from the strip, −276.450684, yaw −16452. Leaves 1186 for 1044. |

The last two positions are outside the 890. Each supports the finish if given −320.211304 and yaw −11646 once. Facing alone gives the right walls but reaches 1189 on update eight or nine instead of seven. Speed alone also misses.

For all fourteen assisted tests the [camera-adjusted first 58 sticks](finish.csv) are followed by [upper](../incoming-1189/finishes.csv) from 59. With A inherited Mario lands on 1033 at launch +2, breaks the box at +61, sees the matching child at +70 and uses that same star in action 0x1904 at +173. With A up these same continuations land but leave the box intact. There is no claim about other A-up finish inputs.

[Stick comparisons](sticks.py) test all 65,536 raw stick pairs with C-up on the last C-up sample of each of the four routes, A inherited. Continue one representative per immediately observed position, velocity, action, floor, speed and facing to the first departure from deceleration or sample 3722. The 372, 421, 430 and 430 representatives for dash, coast, wide and near respectively give no paired launch. All 136 exact negative-speed observations occur on coast. The closest negative arrival in this search is 38.132 units away on a near variant. The grouping does not establish equivalence of all later states.

## Speed and facing at the two alternative positions

[Static tests](bands.cpp) on wide and near try all 65,536 facings at each actual speed. Respectively 1,824 and 1,815 headings give 1186, 1041 and 1189 as the first three turns within 20 updates. None produces the pair. At the supplied −320.211304 exactly three facings at each position give the paired airborne exit, −11648 through −11646. JP checks pickup for all three and misses on the adjacent yaws.

At yaw −11646 require turns on updates 1, 4 and 7 with no other turns, and a paired airborne exit on 11. The filter tests every binary32 magnitude from the respective achieved value through 321, with negative speed.

| Starting position | Passing magnitudes | Count |
| --- | --- | ---: |
| wide | 320.21044921875 to 320.25787353515625 | 1555 |
| near | Same interval except 320.21051025390625 | 1554 |
| Original upper point at Z = −4663.193359375, scanned from 283.599609375 | 320.20269775390625 to 320.249542236328125 | 1536 |

JP confirms pickups at the wide and near endpoints, the two adjacent outside misses and the one-value gap on near with pickups on either side. A faster value can fail between two successes. The intervals concern a fixed starting point, heading, timing and static model. They do not establish a global minimum.

## Working backward

[Reverse geometry and JP checks](reverse.py) start from all 890 points. Require an outward rail departure at X ≥ 620 with the plane, projected span and height bounds of [prior.py](../even-1189/prior.py), unit deceleration, floor normal Y from 0.97 through 1, heading −11646, no intervening pushes and one unit of coordinate slack. The only candidates are the coplanar 1044/1049 triangles two updates earlier.

Reversing eight rounded quarter movements on the projected static floors gives exactly two X/Z predecessors per point. X is 1478.7445068359375 or 1478.74462890625. Add 279.07275390625 to the pre-1186 Z to get the required 1044 Z. An additional assumed plane tolerance of 50 ± 0.01 leaves 1062 candidate positions for 533 targets. Under the further alternating corridor assumptions the earlier planes are 1185/1186, 1048/1050, 890/1183 and 1048/1050, three updates apart.

On the prepared upper history, one update before 1044, fix X = 1619.87353515625, Y = −2129.86767578125, speed +323.211304 and yaw −19922. Of 4096 Z substitutions, 891 consecutive values from −4268.6669921875 to −4268.232421875 yield pickups. Ten values from −4268.3193359375 to −4268.31494140625 yield nine distinct exact members of the 890 after a game-generated 1044 turn.

## Where the fast return runs out of distance

[Travel calculations](budget.py) assume ordered road crossings, at least one unit of magnitude lost per update and no displacement beyond each movement's speed allowance. The mouth test grants the whole crossing movement. It needs at least 366.211304 for the 890 with unrestricted approach, 367.211304 for their 1044 predecessors and 372.211304 for the earlier 1185 area. An ordinary two-update approach to the specified 1048 turn requires 377.211304. The [conditional rear limit](../../proofs/Transport1042.v) of 376.808 would leave 92.477 units missing there.

On dash the mouth magnitude is 376.211304. At sample 3652 the 1008/1007 reflection leaves −338.211304, yaw 9468. With the later road crossings and the incoming yaw −19922 for nine quarters through 1044, the remaining travel is **34.927 units short**. Even with eight quarters the tested 891-point slice is 29.985 short. These calculations allow floor normal Y from 0.97 to 1, one coordinate unit of slack and at most 400 total push along the 1044/1049 normal on the final update only. For the more general eight-quarter case dash needs over 209 units of correction and X below 1574.795 immediately before 1044.

Moving the prepared start west can satisfy this last requirement. Two updates before 1044, change only X/Z on the upper history, retaining Y = −2114.735596, speed +324.211304 and yaw −19922. All five tests below give the same 1044 exit, reach the exact target at Z = −4663.193359375 and collect. The last column compares 14 movements from dash at 3652 with the lower bound on distance to the new point. A positive number leaves the test inconclusive.

| X | Z | X one update before 1044 | Distance allowance minus lower bound |
| ---: | ---: | ---: | ---: |
| 1802 | −4154.475098 | 1500.088 | +20.541 |
| 1822 | −4155.620117 | 1520.088 | +11.478 |
| 1842 | −4156.765625 | 1540.088 | +2.162 |
| 1852 | −4157.337891 | 1550.088 | −2.590 |
| 1872 | −4158.483398 | 1570.088 | −12.275 |

**[Follow-up on X = 1802](../bend-1802/README.md)** — The copied Y is 0.672607 below the deck there. All five pickups also work at their actual floor heights. The +20.541 margin leaves the final direction unrestricted. Reserving even the final unpushed quarter leaves dash 122.440 units short at 3652. Working back seven quarters from X = 1802 leads to a drop from rail 888 that forces Mario airborne.

[An additional diagnostic](eight.cpp) grants one arbitrary facing after any completed dash sample from 3608 through 3666. At 3666, keep the position and signed speed and grant yaw −19922. Of 3,866,624 trials, 1,353,042 remain in the model with +324.211304. None turns on 1044/1049 on the required second update after a clear first update. The nearest positive arrival to the X = 1802 example is 1452.087 units away. This leaves a specific problem of turning and travelling toward decreasing Z much earlier. Another facing adjustment at the end of this return alone is insufficient.

## Static search at the target speed

[scan.cpp](scan.cpp) checks the [static movement model](../late-1042/search/README.md) against both 63-sample JP traces. It also reproduces the target and launch from the prepared upper departure at 1044. The room starts hold yaw zero and begin at Y = −4587 and Z = 6475 with a first exit movement of −(320.2113037109375 + n), for n = 43 through 62. Every binary32 X from −7536 to −5178 is tested. A turn or model exit on the initial movement stops a trial. The facing tests grant one of 65,536 facings once at each completed sample from 3608 through the target time.

| Test | Starts | Surviving at −320.211304 | Also at yaw −11646 | Nearest negative arrival in X/Z |
| --- | ---: | ---: | ---: | ---: |
| [Rear grid](counts.csv) | 96,583,700 | 7,577,246 | 0 | 944.800 |
| [Earlier even line through 3664](counts.csv) | 3,735,552 | 1,289,846 | 25 | 1410.476 |
| [Dash through 3670](dash.csv) | 4,128,768 | 1,515,272 | 14 | 87.799 |

None of the negative arrivals is on the target strip or turns on 1186 on the next update. Of those with the correct facing too, the closest remains 1934.838 units away. These are hypothetical states, outside the Rocq boundary. The static model omits general action changes, ceilings and dynamic objects. The results leave alternate ways to generate speed, redirect earlier or change action open.

## Reproduction

From the workspace root use the [guide variables](../../docs/guide.md) and local [surface dump](../late-1042/search/README.md). Keep game data and binaries out of Git.

```powershell
$study = "$pss/instrumentation/pre-1186-890"
$out = "build/pss-tyler/corner-study"
& $python -B "$study/verify.py" $movie --limits --export "$out/dash890"
& $python -B "$study/reverse.py" $movie
& $python -B "$study/budget.py" $movie
& $python -B "$study/sticks.py" $movie
& $python -B "$pss/instrumentation/even-1189/verify.py" $movie --export "$out/input890"
```

Use Ubuntu-24.04 from the workspace root for the static checks.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/pre-1186-890
out=build/pss-tyler/corner-study
for prog in scan bands eight; do
  g++ -std=c++17 -O3 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include "$study/$prog.cpp" -o "$out/check-$prog"
done
(cd "$out" && export OMP_NUM_THREADS=7 && ./check-scan < input890 > counts890.csv && ./check-scan dash < dash890 > dash890.csv && ./check-eight < dash890 && ./check-bands)
diff --strip-trailing-cr "$study/counts.csv" "$out/counts890.csv"
diff --strip-trailing-cr "$study/dash.csv" "$out/dash890.csv"
```

# Can the fast rear turnaround reach 1185 in time?

**None of the controller branches tested joins the working sequence.** A two-input change to the fast return reaches 1185 at +292.308228. A different route avoids both 1007 and 1008 but arrives slower. The fastest one-time change of facing in the search reaches +319.783966 and goes to 1048. An assisted exit at +324.841644, yaw −19886, completes the box-star pickup. nim identified T11 and Kieran developed the reference recordings.

## Controller results

All routes use the ordinary PSS spawn after the prepared castle approach and the [982 east charge](../east-charge/README.md) through sample 3584. Inputs are numbered by completed movie samples. [verify.py](verify.py) defines the routes in `sequences()`. [observations.csv](observations.csv) records sign-changing turns and selected checkpoints. The JP controller rows match with A up and A inherited. The target box stays intact and there is no paired launch through 3720.

| Route | Change | Result |
| --- | --- | --- |
| [quick](../early-east/README.md) | Original fast rear turn | −376.783966 at the chute mouth. Turns on 1135 at 3637, pushes against 1008 then 1007 at 3652. No 1185 reflection by 3720. |
| fork | Change only 3607 to C-up with stick (13, −47) | Keeps −376.783966. The last push changes to 1139 after touching 1135 at 3638. Avoids 1007 and 1008 through 3666 but is still at X = −4172.159 when speed drops to −324.783966. |
| late | Change 3603 to (−20, −8) with no buttons and 3607 to C-up with (−120, −120) | Mouth −375.308228. Turns on 1135 and 1007, takes a detour including 1189 and 1045, then reflects on 1185 at 3697 with +292.308228 and yaw −9884. |
| side | Use [fast42](../into-1042/inputs.csv) with (−37, −77) and C-up at 3626 | Angled return. Avoids all 1007 and 1008 pushes through 1185 at 3702, +286.883850 and yaw −10589. |

Released-A US observer logs for fork and late agree with JP for every sample 35–3720 on action, XYZ, velocity, signed speed and facing (7,372 comparisons). The first launch waits expired. The late log completed and a second fork run supplied the complete fork log. No prepared result below relies on the US logs.

Both actual 1185 departures have positive Z velocity. Both go to 1048. The working line needs negative Z velocity to reach 1044. On late, the last sample at or above the new target magnitude would be **3664** with uninterrupted unit losses. Mario reaches the wall 33 updates too late.

## Can the stick change the route?

At 3607 with A up, hold C-up and test all 65,536 raw sticks. Group the results by X, Z, action, action argument, action state, speed and the upper 12 bits of facing. There are 236 groups. Try the first stick per group with the original 3608 stick and neutral controls thereafter. Of the 235 representatives with 382.783966 magnitude at 3608, 188 turn on 1135 then 1007 and 19 first turn on 1139. The other 28 take neither sequence. No representative reaches 1185 while preserving enough speed. The grouping is a search heuristic and does not prove that all later states within a group agree.

Starting immediately after 3608 on quick, test all 256 combinations of B, Z, L, R and four C buttons on each of three schedules through 3652. These are a constant mask with a centered stick, the same mask with alternating extreme sticks, and alternating neutral and a masked extreme input. With both A histories, all 1,536 schedules (67,584 updates) reproduce the same action, position, velocity, speed, facing, floor and first-person camera indicators as the neutral run. This leaves other input schedules open.

## Granting one arbitrary turn

[angles.cpp](angles.cpp) replaces the facing after any one of the 44 completed quick samples 3608–3651 with any 16-bit value. It keeps position and speed. This gives 2,883,584 diagnostic branches in the [static deceleration model](../late-1042/search/README.md), up to sample 3720, an exit from the model or a magnitude below 240. No positive 1185 exit reaches 324.84 and none is within ten yaw units of −19881. No branch completes the five consecutive turns starting with a positive 1185 exit.

The following cases also replay in JP after a single change of facing with A inherited.

| Sample changed | Supplied facing | 1185 sample | Speed | Exit yaw |
| ---: | ---: | ---: | ---: | ---: |
| 3637 | 26969 | 3676 | +314.783966 | −9069 |
| 3648 | 26880 | 3672 | +318.783966 | −11492 |
| 3651 | 29719 | 3671 | **+319.783966** | −8323 |
| 3610 | 795 | 3691 | +299.783966 | −14673 |

The fastest exit follows 1196, skips 1008 and goes to 1048 four updates later. Its Z velocity is +222.978. The last case comes within 0.013 horizontal units of the [original 1185 position](../into-1044/README.md) on a later visit. This is a finite test of a single steering change. The model omits general action transitions, ceiling interactions and dynamic actors.

## A lower-speed finish through 1185

In a separate JP test with A already held, use the [alternate near route](../alternate-1042/README.md) through 3683. Supply XYZ (1928.389410, −2086.941614, −3948.240949), signed speed −325.841644 and facing −12230 once. The verifier gives the precise input values. Run neutral for 17 updates. No further game state is supplied.

| Sample | Turn | Signed speed | Facing |
| ---: | ---: | ---: | ---: |
| 3684 | 1185 | +324.841644 | −19886 |
| 3687 | 1044 | −321.841644 | −11682 |
| 3690 | 1186 | +318.841644 | −20434 |
| 3693 | 1041 | −315.841644 | −7590 |
| 3696 | 1189 | +312.841644 | −14060 |
| 3700 | 903 and 1034 at T11 | +308.841644 | −14060 |

The new 1185 XYZ is (2224.043945, −2102.030518, −4072.885254) with velocity (−306.683075, 0, −107.086792). The 1044 position differs in Z by one binary32 step from the previous exact target. Use [finish.csv](finish.csv) for the first 29 post-launch updates, then resume the alternate near finish at +30. Mario lands on floor 1033 at +2, breaks the target box at +61, spawns its child at +70 and uses that same star at +173 in action 0x1904. Even headings remove the odd-yaw obstacle for pure reflections starting at yaw zero. This test supplies the approach and does not establish its reachability or a minimum speed.

With A released, the same preparation and inputs also reach the pair and land on 1033 but leave the box intact through +173. This difference concerns the tested finish controls only.

## What Rocq checks

[Direct1185.v](../../proofs/Direct1185.v) is part of the [PSS capstone](../../proofs/MainTheorem.v) for both US and JP. It bounds paths with arbitrary intervening turns, including ones that never visit 1008 or 1048. The endpoint for most bounds is **two movements before leaving 1185**. Working backward matters because Mario has to move toward decreasing Z on those two movements, after first travelling a long way toward increasing Z.

Take T between 321.841644287109375 and 321.97589111328125, inclusive. The two working lines leave 1044 at the endpoints. Assume magnitude at least T + 3 at 1185 and a loss of at least one per update. Then two movements earlier Mario needs at least T + 5. The [step allowance](../../proofs/Transport1042.v) counts the first future movement at the stated cap and bounds how many movements fit before speed runs out. Extra travel is the sum of positive allowances for horizontal displacement beyond a movement's speed magnitude.

The geometric assumption for the final two movements is **0.4 ΔX + ΔZ ≤ 1** in total. The original incoming yaw −12235 and the new −12230 with negative speed use the same direction (+0.922109, −0.386931). Motion in this direction and pushes along the normals of 890, 1183, 1185 and 1186 each have nonpositive projection, allowing one unit of error. The proof takes the projection bound as a premise. [prior.py](prior.py) and [budget.py](budget.py) separately check the table direction and push coefficients.

| Starting point and allowed route | Required distance | Maximum before extras | Extra travel proved necessary |
| --- | ---: | ---: | ---: |
| Quick after 3637, three cuts, broad 1185 area | 8945.260 | 8847.384 | >97 |
| Rear after 3608, variable bend time, six cuts, broad area | 19529.787 | 19514.440 | >15 |
| Same rear family to the recorded 1185 area | 19574.907 | 19514.440 | >60 |

Distances are rounded from the rational projections in [budget.py](budget.py). The last column gives the strict Rocq conclusions. The broad departure region is X ≥ 2180, Z ≥ −4104. The recorded region is X ≥ 2224, Z ≥ −4073. Both actual assisted departures lie in the latter.

* **After 3637** start at X ≤ −5807 with next magnitude ≤352.784. Cross X = −2003, −31 and 620 in order on the [projected road](../../docs/transport-1042.md). At most 26 movements fit before the final two. A separate result without the projection assumption needs over 17 extra units to reach X ≥ 2180, Z ≥ −4000 one update before the exit at magnitude ≥ T + 4.
* **After 3608** start at Z ≥ 6092 with next magnitude ≤381.808. Allow any bend point satisfying X + Z ≤ −10187, then cross X = −2003, −31, 308, 620, 919 and 1184 in order. At most 55 movements fit before the final two. The last two cuts are new. The proof checks upper Z bounds of −5544 and −5235 for projected upward-facing triangles spanning or overlapping the height band −2700 to −1800. The earlier nine-cut theorem still uses its original nine cuts. Quick at 1135 has X + Z = −10196.439 and fork at 1139 has −10188.048. The verifier checks no excess chord length on quick through 3652. No claim is made that every continuation obeys the same assumptions.

### Can an ordinary wall replace 1048?

The separate [preceding-wall calculation](prior.py) works backward from X in [2224,2225], Z in [−4073,−4072], yaw −19887 through −19876 and the two target speeds or any intermediate magnitude. It filters 606 static walls without requiring alternating rails. Assume the previous turn leaves the wall outward at plane distance 49–51 with nine units of projected span slack. The approach stays in X = 620–2275 with unchanged heading, unit losses, floor normal Y in [0.97,1], at most one unit of coordinate error and only final-update right-wall pushes with Z correction between zero and 0.032 times the opposing X correction. These hypotheses leave only **1048 or 1050**, three updates earlier, X between 1499 and 1502 and Z between −3719 and −3692. At wall-test height ≥ −2024 only 1048 remains. This finite screen does not exclude a turn in the road interior or establish that every wall contact meets the assumptions.

### Where the result leaves the search

Retiming the same bend with ordinary movement cannot pay the travel deficit. The next useful test is a **shallower bend before 1135** that keeps the speed of the rear return. For the recorded 1185 area the [previous nine-cut bound](../into-1044/README.md#what-rocq-checks) requires at least 371.841644 at the chute for the slower finish with no extra travel. A turn with X + Z > −10187 would leave the new family of excluded bends. Neither condition guarantees success. Skipped cuts, additional displacement, less speed loss or a different approach to T11 remain open.

## Reproducing the tests

Use the [guide](../../docs/guide.md) variables from the workspace root. The optional stock comparison takes `--stock build/pss-tyler/into1185/checked` for the two released-A logs. Keep local movies, ROMs, logs and surface data outside Git.

```powershell
& $python -B "$pss/instrumentation/into-1185/verify.py" $movie --holds --sticks --export build/pss-tyler/corner-study/q85
& $python -B "$pss/instrumentation/into-1185/prior.py"
& $python -B "$pss/instrumentation/into-1185/budget.py" build/pss-tyler/corner-study/surfaces
```

Use the [surface dump instructions](../late-1042/search/README.md). Build `angles.cpp` with `-std=c++17 -fopenmp -O3 -ffp-contract=off` and the decomp include path. Run in the directory containing `surfaces` with `q85` on standard input. Sort numerically by the first field and compare with [scan.txt](scan.txt). Its whitespace-separated columns are the sample, 1185 reflection count, positive count, positive count ≥324.84, positive count within ten yaw units of −19881 and full sequence count, followed by six value/input-yaw pairs. Those pairs give maximum 1185 magnitude, maximum positive speed, maximum positive speed without a previous 1007/8/9 reflection after the change, maximum positive speed off 1186, maximum negative magnitude off 1044 immediately following a positive 1185 turn, and closest positive 1185 XZ distance to the original target. Counts refer to events and may include multiple visits per branch.

# How much room is there before 1041 and 1189?

**Two starts 251.543 units apart before 1041 can feed the working 1189 exit.** The corresponding spread along the wall is under one unit. In these tests a position error across the road is much easier to absorb than a similar error along it. A search using only the distance to one known incoming point would lose working lines.

This is a [finite static JP geometry search](inverse1041.cpp) using the [quarter-step ground calculation](../late-1042/search/motion.h). It works backward from the [prepared pickup through 1041](feed1191.md#using-the-earlier-1189-turn-to-collect). It assumes continued first-person deceleration and supplies each starting state. It cannot settle controller access, air steering or collection. nim identified T11 and Kieran developed the reference recordings.

## Starting one movement before either turn

The target after 1189 on sample 3674 is X 1903.3, Z −5795.4, forward speed +315.6427001953125 and yaw −14322. Treat the rounded position as a center with radius 0.5. Also require three more movements without a turn, then consecutive upper 903 and 1034 or 1038 pushes in one quarter-step, leaving the ground with X ≥ 919 on 3678. The search tests the drop independently of position error. In these grids every passing drop is within the target radius.

| Start | Speed and yaw | Floor starts | Required order | Exit within 0.5 | Also paired drop | Drop without initial wall contact |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 3673 before 1189 | −316.642700, −7328 | 1,095,167 | 147,881 | 345 | 247 | 212 |
| 3670 before 1041 | +319.642700, −20696 | 1,158,139 | 127,290 | 318 | 226 | 188 |

For the first row test every integer X from 1300 through 2400 and Z from −6400 through −5000. For the second row test X from 950 through 2100 and Z from −5600 through −4300. Use a floor query from Y −1000 accepting heights in [−3000, −1750]. The second row permits either 1041 or 1045 on the first update. All 226 drops use 1041. For gaps of one to seven movements between this turn and 1189, only gap three completes the required order. Each gap uses the same second grid and incoming yaw, with starting speed equal to target speed plus gap plus one. No other turn is allowed. The first row turns immediately on 1189.

An initial contact is any push in the starting position checks before movement. Removing these leaves the following pairs of extreme integer starts.

| Before wall | First X, Z | Second X, Z | Separation before | Maximum separation after that turn across all clear starts |
| --- | --- | --- | ---: | ---: |
| 1041 | 1410, −4936 | 1655, −4993 | 251.543 | 0.746 |
| 1189 | 1702, −5557 | 1955, −5707 | 294.124 | 0.707 |

For a wall normal (nx, nz), measure distance along the wall by **nz × X − nx × Z**. Among successful starts without initial contact the range is 4490.974…4491.879 before 1041 and −3920.928…−3919.839 before 1189. The normal components are (0.974274218, −0.225365922) and (−0.861152947, 0.508345783) respectively. Each successful position also has to satisfy the floor and quarter-step checks. Neither range certifies every point inside it.

On 3670 the five clear successes on floor 1512 are **(1649, −4991), (1651, −4992), (1652, −4992), (1653, −4992) and (1655, −4993)**. The other 183 are on 1514. On 3673 there are 178 on floor 1508 and 34 on 1507. The first movement contact with the turning wall can happen on any of the four quarters. Counts for 1041 are 47, 47, 46 and 48. For 1189 they are 54, 52, 53 and 53.

## Varying yaw while keeping the same drop

On each successful start without initial contact, vary the input yaw by every integer from −256 through +256 relative to the original. Keep the turning order and position test and require the same paired drop. This check relaxes the departure yaw only.

- Before 1041 all 188 accept every yaw from −20704 through −20696. A subset of 90 also accepts each yaw from −20710 through −20705.
- Before 1189 all 212 accept −7328 through −7314. A subset of 79 also accepts −7329.

No other tested yaws pass. Only the original inputs yield exactly −14322 after 1189. The adjacent passing headings include odd values, so an odd-yaw controller trajectory can still be worth testing. The altered headings need their own pickup checks.

## Sampling the turn surfaces

For 1189 itself, sample 4,097 binary32 Z values at 1/2048 spacing from −5796.5 to −5794.5. Solve X = (50 − offset − nz × Z) / nx in binary32. Keep the exact +315.6427001953125 and −14322. One consecutive run of 1,263 points produces a paired drop, from **(1903.175049, −5795.658691)** through **(1903.538818, −5795.042480)**. The rounded target is about 0.024 units from this offset plane.

For other predecessors test possible departures with the required heading from each selected vertical wall's radius-50 plane. Use the wall's projected axis at 1/8 spacing, extending the vertex range by 50 at each end. The plane can extend beyond its triangle. Select walls overlapping X [−3200, 6200], Z [−8000, 0] and Y [−3000, −1750] including the wall's five-unit Y margin. Use the same floor filter as above. Require an outgoing yaw difference from the normal below 10922 for positive speed or above 21845 for negative speed. Allow one to ten movements to the next turn with no intervening turn. Increase the starting speed magnitude by the allotted movement count.

- **Feeding 1041.** Of 66 sampled wall triangles only the shared 1185/1186 plane supplies successful drops, with a three-movement gap to 1041 and three more to 1189. Six Z samples pass, −4729.250 through −4728.625 at +321.642700 and yaw −20696. The 1187/1188 plane gets the order but misses the target by 31.397 units at its closest.
- **Feeding 1189 directly.** Of 56 triangles only the 1041/1045 plane passes, again at gap three. Six Z samples pass, −5120.000 through −5119.375 at −318.642700 and yaw −7328. The 1037/1042 plane comes within 77.362 units at its closest.

These offsets describe hypothetical departures. Sampling shared planes does not identify which triangle would actually turn Mario. Other timings, speeds, actions and off-grid starts remain open.

## JP continuation checks

[Replaying all 473 passing starts](check_inverse1041.py) reproduces the ground positions, 1189 exit, paired drop and 1033 landing under both A histories. Use row 13292 through 3670 or 3673 as appropriate. Supply each position, floor, floor height, angle and speed sign once. The magnitude already agrees. After the drop, use one fixed 59-poll continuation per starting sample. With inherited A, all 473 break the box on 3739, spawn the child on 3748 and use it on 3851. With A up, all 473 land but miss the box. These preparations do not supply a controller history to their starting states.

## Reproduction

Use the [local JP surface table](../late-1042/search/README.md) in Ubuntu-24.04 from the workspace root.

```bash
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/inverse1041
g++ -O3 -ffp-contract=off -std=c++17 -fopenmp -Ireference-sm64-decomp/include "$f/inverse1041.cpp" -o build/pss-tyler/inverse1041/test
(cd build/pss-tyler/corner-study && ../inverse1041/test ../inverse1041/starts)
```

The output file contains the gap (zero for 1189 only), the 1041 and 1189 quarter contact masks with bit zero for quarter one, the drop flag, exit error and five groups of X, Y, Z, speed, yaw and floor. The groups give the supplied start, the first turn when present, 3673, 3674 and the paired drop when present. Entries passing the exit radius alone remain in the file with a zero drop flag.

Then from PowerShell in the workspace with the [guide variables](../../docs/guide.md), run

```powershell
& $python -B "$pss/instrumentation/fast-reset/check_inverse1041.py" $movie build/pss-tyler/inverse1041/starts
```

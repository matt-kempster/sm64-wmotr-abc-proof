# Can we turn downhill before 1050?

**We can get to the corner fast, or turn downhill on its edge in a calculation. Neither line stays in the pin.** West means decreasing X. Downhill here means decreasing Z. With backward speed, facing and travel point in opposite directions. The +281.633423 comparison speed comes from [a particular sustained brake](pin-sustain.md), so a slower or different mechanism could still work.

## What the controller actually does

The [JP replays and pad inputs](../instrumentation/fast-reset/pin_before_inputs.md) start with the usual floor 982 charge. The following three approaches match with A held from entry and with A up. No new A press was used.

| Approach | Observation | What stops the line |
|---|---|---|
| 1135 → 1008 → 1200 → 1194 → 1188 | At 3682, six pushes by 1050 put Mario on 1541 at X 1476.838, Z −2786.004 and +296.885925. | He is moving west and uphill (−116.552, +273.051) in deceleration. He falls at 3683. The two camera flags clear at 3684. |
| 1184 → 1186 → 1048 → 890 | At 3680 Mario leaves 1186 at −310.343475, yaw +24912. He leaves 890 at −302.343475, yaw +24790. | He starts that last crossing too far uphill, at Z −2838.124. He goes over the edge at 3692. |
| 1183 → 1048 → 890 → 1050 | Moving the 890 turn to Z −3215.766 with yaw +21036 makes Mario hit 1050 at 3704. | He leaves at +285.238983 with yaw +11854, east and uphill. |

Across these three routes, 9,180 movement branches found no fast braking or positive westward and downhill road motion on 1220 or 1541. An inherited-A refinement of the first line got within **3.162** horizontal units of the reference point (1480, −2786.16) at +296.877167. This is a distance to a reference point, not the radius of a working entry.

For the first line at 3682, the calculator kept the recorded position and speed and granted immediate braking. Of all 65,536 signed facings, precisely **−25040 through −24049** sustained the local strip test to +315.1. Starting at −4196, the least change would be 19,853 yaw units (109.06°). Granting braking at the actual facing fails. The strip test ends on 1541 with 1478 < X < 1481 and Z < −2785. It does not check an exit or star.

## Why replacing a single turn is difficult

[The one-turn calculator](../instrumentation/fast-reset/pin_last_bend.md) changed the heading on each of 25 earlier samples on the original route, with both speed signs. Among 3,276,800 trials the 584 downhill branches all turned east at 881. A supplied second turn plus braking can hold the pin from some arrivals. Neither change has a controller method on those lines.

[Before1050.v](../proofs/Before1050.v) checks 58 static wall triangles in each edition. Their X and Z bounding boxes overlap X 1150…2500 and Z −4697…−1300. The proof allows these normals in any order, regardless of distance. It uses ordinary glancing checks, a sign flip per reflection and no other steering. A wall can push Mario without counting as a reflection.

* For a southeast approach to 1193 or 1194, followed by 1185 or 1186, positive starting speed gives an exit yaw from −8973 to −5137. Backward starting speed gives +23796 to +27632 with negative speed. Turning next on 1048 or 1050 gives eastward, uphill travel in both cases.
* A pair of local turns changes the angle by at most 1200 units modulo a half turn. The glancing guard rules out the apparently shorter path through an almost axial heading. Near that axis only the end walls can turn Mario, and a pair of those changes the angle by at most 204.
* From +294.689056 the route can spend at most 13 one-unit losses and stay at +281.633423, even granting half a unit of total extra speed. Reaching positive speed again requires an even number of turns. This excludes the original positive approach with ordinary local turns under that budget.

| Positive starting state | Ordinary turns to face west and downhill at positive speed | Turns to enter the slow brake's −24544…−24529 bin |
|---|---:|---:|
| Any qualifying 1193 → 1186 exit | ≥14 | ≥26 |
| Actual 1186 exit at yaw −5539 | ≥20 | ≥32 |
| Separate 1188 route at yaw −4196 | ≥22 | Not needed for the exclusion at 3682 |

The [angle calculator](pin_before1050.py) attains the first two rows in its relaxed angle model. Run it from this directory with Python. Its example orders ignore physical access. The 22-turn bound applies from the specified heading with all subsequent normals in the same set. At 3682 only 15 one-unit losses remain. At the earlier +305.886 exit from 1188 the budget alone does **not** rule out 22 turns.

## Why a backward departure is different

A single end wall can turn yaw +24544 into −24544 while switching speed from negative to positive. But that angle calculation ignores where the wall is. The proof also bounds a single straight approach to such a wall. It allows a sum of negative-speed movements along the chosen table direction, plus total corrections (dx, dz) including rounding. It assumes the query lies in the wall's X span and within 51 units of its Z span. See `correction` for the exact heading and height conditions.

From X ≤ 2275, Z ≤ −4040, reaching a suitable wall requires 12 dx + 11 dz ≥ 1906. From the early 890 window at X 2224…2226, Z −2900…−2810, for faces reaching Y −1965 or higher, it takes at least one of dx ≥ 49, 11 dx + 13 dz ≤ −6615 or 12 dx + 11 dz ≥ 1588. Both measured backward headings fall inside the checked +24000…+24975 range. These are necessary corrections for the straight segment. Extra turns or action changes require a new segment.

## The exact edge turn

The [position calculator](../instrumentation/fast-reset/pin_890_edge.cpp) first reproduces the 1186 → 1048 → 890 crossing exactly at 3688. It then supplies departures from X 2225 on 1583/1584 every quarter unit along Z −4043…−2810. At −302.343475, 4,928 road positions times 1,024 yaw bins from +16384 through +32752 give **zero** positive southwest first turns within 20 movements. At +24790, moving the start to Z −3668 brings Mario within 0.013 units of the reference point. He is still moving backward at −298.343475.

The [existing support proof](../proofs/RoryThird.v) leaves a special case at exactly X 1456 for an isolated 894 turn with road support. To test it I varied the starting speed magnitude from 285.633423 to 320, Z from −3950 to −3350 by ones and yaw from +24000 to +25280 by sixteens. The calculator looks for one speed bracket per position and yaw that puts the fourth quarter of the fourth movement at X 1456. This is a targeted search. It does not assume that contact outcomes are globally monotone.

Of 15,047 exact X matches, **2,283** turned on 894 and stayed on 1220 for that update. Exit speeds ranged from +281.639923 to +306.160950. For example, X 2225, Z −3640, −293.262024 and yaw +24784 gave X 1456, Z −2760, +289.262024 and yaw −24784. The calculator supplied the start. No controller route to this turn has been shown.

**All 2,283 fell on the first quarter of the next movement**, whether continuing deceleration or granting an immediate brake. In all 4,566 tests the lower wall moved Z to about −2786 and the upper wall to about −2760. Neither restored X. The floor query selected the death plane, 1653.

Rocq's `after894` covers a continuum around those tests. From X 1456, Z −2760 with yaw −25280…−24000, a quarter-step scale (speed times vertical floor normal divided by four) of 68…80 and at most 0.25 coordinate error, the proposed X is 1394…1413 and Z is −2822…−2803. Even allowing ±40 more X displacement and −20…+80 Z displacement relative to the lower push to −2786, the truncated floor coordinates cannot have a live static floor. The mesh and direction tables are checked for JP and US. The proof assumes this displacement pattern. The calculator checks the actual pushes for the examples.

## Which change would matter?

I retested the 2,283 supplied exits with an immediate brake. For each one I separately tried every sixteenth yaw, east shifts of 0.25…100 in quarter units and downhill shifts of 0.25…50 in quarter units. No single change sustained the strip test. Combining east and downhill shifts of 1…60 and 1…50 respectively, in whole units, allowed 2,146 of the exits to hold somewhere on the grid. I used the floor height at each new position.

The nearest successful grid change was **one unit east and 17 downhill** for a supplied exit at +304.923676 and yaw −25248. Starting at X 1457, Z −2777 gives a first proposed point of X 1406.906738, Z −2834.002686. It just misses the radius-24 end wall test. The radius-50 test then catches **both** 894 and 1050. This restores X to 1505.860. The next three quarters alternate lower, upper and lower paired pushes. The brake reaches +315.145081 after 81 updates.

That 17.029-unit shift is a grid example, **not** a demonstrated input, a minimum over all trajectories or a continuation from the actual 1188 pass. The isolated 894 reflection itself puts Z back at −2760. Moving its incoming contact along the wall while keeping that same exit cannot supply the shift. A better target is a different final turn that leaves Mario **inside the road** with a first braking step that misses the lower end wall but catches the upper pair. Check both wall queries before spending time optimizing the speed of any such route. No pickup or global exclusion follows from this study.

## Reproduction

The local JP input study linked above gives the movie and script commands. To reproduce the +296.885925 line without looking up the numbered stick prefix, use the usual floor 982 run through sample 3584. The only buttons before C-up in this suffix are the inherited A state, or no buttons for the control.

| Samples | Raw stick |
|---|---|
| 3585 | (−15, −120) |
| 3586–3588 | (−15, −119) |
| 3589 | (−45, −79) |
| 3590 | (−15, −119) |
| 3591–3594 | (−16, −120) |
| 3595–3597 | (−17, −127) |
| 3598 | (−17, −121) |
| 3599 | (−18, −128) |
| 3600 | (−2, 101) |
| 3601 | (0, −117) |
| 3602 | (−2, −66) |
| 3603 | (−28, −117) |
| 3604–3606 | (0, 0) |
| 3607 | (8, −46) with C-up |
| 3608 | (0, −120) |
| 3609 onward | (0, 0) |

For the calculators, run the following from the PSS proof directory with the existing local geometry. The separate [one-turn experiment](../instrumentation/fast-reset/pin_last_bend.md) has its own command.

```bash
python3 -B docs/pin_before1050.py
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_890_edge.cpp -o build/pin_890_edge
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_890_edge")
```

In the existing Ubuntu proof switch, the selected audit passed with 138/138 modules connected, six allowed foundations for the main theorem and four for this new module. The check covers the stated conditional results. The JP runs and finite calculator experiments are separate evidence.

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Before1050 before1050_checked
```

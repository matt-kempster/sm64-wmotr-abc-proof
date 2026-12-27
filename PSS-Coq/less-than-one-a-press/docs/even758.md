# What would have to change at wall 758?

**A different position can survive 758 at exactly the right speed. The four-turn return cannot turn that change into the required heading.** Starting one update earlier with the controller worked. The new proof also explains why a different angle at the chute alone is a poor target. We still have no controller-only pickup of the box star.

## What to try with a controller

Start with [Kieran’s opening and the even-speed line](../instrumentation/even-1189/README.md), holding A before the window warp. Use (−56, −80), (−56, −68), (−122, −44) on samples 3601 through 3603, respectively. Keep the original controls afterward. For the wider bypass see [both full input schedules](../instrumentation/fast-reset/escape758.md). JP reproduced both from the ordinary warp after the castle setup, also with A up throughout. There was no A press in PSS.

| Approach | X after 3614 | Position on 3670 in X, Z | Facing on 3670 |
| --- | ---: | ---: | ---: |
| Original | −5895.000 | 1811.275, −5658.003 | −24158 |
| First bypass | −5895.574 | 1811.255, −5658.005 | −24158 |
| Wide bypass | −5923.000 | 1810.441, −5658.107 | −24158 |

All three have Z 3863.363281, speed −370.211304 and yaw zero on 3614. They have −314.211304 on 3670. Of 720 movement alternatives across the two new schedules and both A histories, 598 retained that final speed. All 598 had the same wrong facing. None got the pair at nim’s T11 or the box in the observation window.

[Wall758.v](../proofs/Wall758.v) explains the cutoff. Use X at the upper wall query, **after** the lower push. With finite X from −6000 to −5700, finite Z from 3000 to 5000 and a passing projected triangle test, the isolated radius-50 query puts X exactly at −5895 if and only if X lies in [−5895, −5795]. Z is unchanged. The two [old approaches](../instrumentation/fast-reset/compareEven.md) merge on quarter two at Z 4047.62890625. A lower push already moved the first to X −5869. The proof checks the local arithmetic and triangle tests. It does not establish which other contacts or floor selections a run may have.

## Working backward from the pickup

At the measured position on 3670, supplying yaw −7554 and one more unit of Z leads to a pickup with inherited A. The [prepared trials](../instrumentation/even-1189/README.md) also give 255 working positions with that yaw and speed. Inverting the ordinary turns in [Even758.v](../proofs/Even758.v) gives the following unique facing requirements for that wall order. These angles concern turning walls. A glancing push can move Mario without changing his facing.

| Just after | Actual facing | Required facing |
| --- | ---: | ---: |
| 758 area | 0 | +16604 |
| 1135 | +15514 | −1090 |
| 1008 | +1532 | +18136 |
| 1199 | +21564 | +4960 |
| 1194 | −24158 | −7554 |

The approach fails at both ends.

* At yaw zero, 758 cannot produce an ordinary turn. A true turn on that wall yielding +16604 would require **+16164 coming in**. However, at +16604 with negative speed, Mario travels west and slightly toward positive Z. From Z ≥ 3800, reaching even the closest Z on 1135 would need at least 7561 units of extra movement toward negative Z.
* Every projected point of 1194 has Z ≤ −6723. The target strip has Z ≥ −5733. At yaw −7554 with negative speed Mario goes toward still more negative Z. A contact on 1194 would need a correction of at least **990 units in Z**, including the wall offset, to reach the strip on that heading.

Those two inequalities are independent of the number of straight updates on each leg. If walking and ground-slide steering edits are allowed anywhere in this fixed order, their summed yaw allowance must be at least 16604. That is a necessary budget, with no guarantee of stick access.

## How many other routes does Rocq exclude?

The proof uses the generated JP and US collision triangles, arctangent and sine tables and the existing ordinary-turn rule with its glancing test. It joins possible facings forward and backward. The following are sufficient conditions for the exclusions.

1. Start at yaw zero. The first turning contact projects onto a triangle at X between −6395 and −5395, Z ≤ 3950 and Y ≤ 0. The second turning wall reaches Y ≤ 0. For two turns the last-wall condition below already gives that height.
2. Use ordinary reflections only, keeping facing between them. For the four-turn test the third wall may be any of the 606 static walls, with 150 distinct normals.
3. The last projected contact has Y ≤ 0. After it, use yaw −7554 and negative speed with total travel scale from 0 through 6500. Allow a total horizontal error vector of length up to 90 between the projected contact plus straight travel and the endpoint. This includes separation from the wall, additional pushes and rounding.
4. The target has X in [1685, 1941], Z in [−5733, −5582] and 9X + 8Z in [−29500, −28400]. The calculator checked all 255 saved starts and two successful fractional neighbors against these inequalities.

**No two-turn or four-turn order satisfies these conditions.** Only four distinct last normals survive the position screen. Neither the forward nor the reverse search needs to assume a particular pair of middle walls. The proof does not force every player path to meet the contact and error limits.

For **six turns ending on 1044 → 1186 → 1041**, the same initial facing and first two wall conditions suffice for exclusion, even without the final position limits. The last three normals also occur on 1049, 1185 and 1045, respectively. They require −19922 before 1044, −11646 after it and −20470 after 1186. Other six-turn endings remain open.

For 1135 → 1008 → one more turning wall → 1044 → 1186 → 1041 the minimum required yaw allowance for steering is at least 182. There is an angle-only match from **+182** if the third wall is 1037 or 1042. The game geometry is the catch. All three projected starts at +182 turn on **1200** after 1008 and then 1193, finishing at −23976. This candidate is neither a successful trajectory nor a controller discovery.

## Finite checks outside Rocq

The [yaw sweep](../instrumentation/fast-reset/yaw758.cpp) tries every signed 16-bit facing separately at the three actual sample-3614 positions. It holds the measured starting speed and floor fixed and uses 56 ordinary ground updates. It stops at a drop, unsupported action or map exit. A supplied yaw here tests a necessary condition in that model. None of these yaw assignments is evidence of controller access.

| Starting X | Completed in model | With −314.211304 | Also within two XZ units of a saved point | Correct speed and yaw |
| --- | ---: | ---: | ---: | ---: |
| −5895 | 32,546 | 17,200 | 53 | 0 |
| −5895.573730 | 32,546 | 17,184 | 53 | 0 |
| −5923 | 32,551 | 17,055 | 39 | 0 |

A separate [X sweep](../instrumentation/fast-reset/escape758.md) covered all 57,345 binary32 values from −5923 to −5895 at yaw zero. All reached −24158. The sweeps do not cover the full Cartesian product of X and yaw, other Z values, other timings or movement transitions.

The [reverse quarter-step check](../instrumentation/fast-reset/last758.md) also rejected the exact 255 saved pairs under its uncorrected final-approach assumptions. Even allowing two simultaneous upper contacts at the last turn, the closest remaining height miss was 47.469 units. The two nearby successful fractional positions reverse correctly.

## The next target

Use the [896-value pre-1041 strip](../instrumentation/even-1189/README.md#a-more-useful-target-before-1041) at X 1622.335449, Y −2234.055420, Z from −5041.174316 to −5040.737305, speed +317.211304 and facing −20470. This is due on sample 3667 under unit losses. A separate controller line reaches the position on 3694 at +288.129761 facing −9467. The successful continuation still needs a change of motion at that point. It gives X 1769.071655, Z −5631.665527 before 1189. A useful search should change the heading or action **before 1008** and reject a prefix if it cannot get east and back in time. Holding the old approach through 1199 already leaves too little travel without extra displacement. A different final mechanism or a different speed may also work.

## Reproduction

Use the two linked JP and inverse-check reports for inputs and commands. For the yaw sweep, compile from the workspace root in Ubuntu-24.04 with the local [surface table](../instrumentation/late-1042/search/README.md). The executable reads X and Z for the 255 held-A pickups on standard input.

~~~sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation
out=build/pss-tyler/escape758
mkdir -p "$out"
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/fast-reset/yaw758.cpp" -o "$out/yaw758"
awk -F, '$9==1 && $13!="" {print $1,$3}' "$study/even-1189/finishes.csv" > "$out/target"
(cd build/pss-tyler/corner-study && ../escape758/yaw758 < ../escape758/target)
~~~

For the proof, run this in the PSS project in Ubuntu.

~~~sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Wall758 wall758_checked PSS.Proofs.Even758 even758_checked
~~~

The audit includes the two modules in the project boundary and checks allowed foundations. Its scope is local collision arithmetic and conditional route exclusions. Establishing a complete controller-only pickup or ruling out every route remains open.

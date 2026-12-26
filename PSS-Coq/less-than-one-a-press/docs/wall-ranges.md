# Facing and travel at each PSS wall

**No controller-only T11 launch or box-star pickup was found.** For four reference directions on wall 1189, the ordinary angle test rules out 22 of 24 projected orders even with unrestricted initial facing. The remaining two need a different entry facing and more speed. One controller path reaches the exact edge of a new Rocq exclusion.

Use the [606-wall table](wall-ranges.csv) and the [24 projected orders](wall-range-orders.json), or open `build/pss-tyler/wall-ranges/index.html` from the workspace. The [wall calculator](wall-orders.md) links to it after regeneration. Select a wall, filter by action and A history, then select a replay to inspect the stick, speed, facing, velocity direction, displacement and actual pushes. The goal field tests a required output. It never changes a replay.

nim identified the T11 spot. Kieran made the reference recordings. JP uses a normal window entry from a castle setup that can be prepared. A stays down from before entry or stays up. The four comparison headings come from earlier work, including prepared finishes. Neither headings nor speeds were set in PSS for these controller observations.

## What the ranges mean

* **Facing** is Mario’s signed yaw. **Heading** measures horizontal velocity by rounding atan2(vx,vz) to the nearest unit of a 65536-unit circle. Zero points along +Z and +16384 along +X. A zero vector has no heading. This display measurement differs from the game's arctangent lookup. The calculator also shows the direction between completed positions. The previous completed update need not equal the instant of impact.
* On an ordinary upper-wall return during very slippery deceleration let d be the absolute signed-16 difference of facing and wall normal. A reflection requires d below 10922 or above 21845. It replaces facing f with signed-16(2 × normal − f) and flips the speed sign. The same guard applies backward. Each normal admits **43,688 facings** for each sign in this conditional test. The ranges in the CSV include both endpoints. Angular admission gives no guarantee of contact.
* For aligned velocity, clear the low four bits of facing and add half a turn for negative speed, wrapping the result. Heading columns progress by 16. Choose facing and sign first. A heading from a different row, sign or action cannot be freely combined with that facing. Wall 770 at sample 3644 on batch2-1181 illustrates this. Facing changes from −5463 to −27305, velocity heading goes from +27296 to −27312 and net displacement points at +30462.
* A JP push means that wall appeared somewhere in the update. A turn match additionally requires consecutive deceleration states, a speed sign flip, that final wall and the predicted reflected yaw. Earlier pushes, glances, low-ceiling or no-floor early returns, slide collisions and air collisions need separate treatment. The [technique inventory](techniques.md) and [steering costs](yaw-costs.md) describe their conditions. A missing sample leaves access unknown.

The [controller exporter](../instrumentation/fast-reset/heading_replays.py) gives **31,163 updates** after removing the initial context row of each of 262 segments. These include the eight [steering examples](steering-390.md) with both A histories. The separate Fixed Camera search for later returns has its own counts. The branches share prefixes. We see pushes on **116** walls and matching turns on **71**. There are 17 matching 1189 visits per A history across ten distinct orders. Eight orders occur in the projection catalog. Two late returns below its cutoff also fail the ordinary −14033 query at 785. No segment recorded the 903 → 1034/1038 pair, box break, child or pickup. There is no global reachability theorem for the other walls or untested inputs.

## What survived the calculator

The [ground calculator](../instrumentation/fast-reset/bend1200.cpp) used the [1200 study](bend1200.md) batches with no substituted state. The 112,728 archived rows and 7,368 camera and aimed-walk rows overlap. Centered first-person deceleration ends at a drop, unsupported step, sample 3730 or a starting speed magnitude below 280. Projected events are kept in order with their source row. The [screen](wall-ranges.py) verifies every turn against its predecessor, sign, elapsed updates and normal. These are projections from logged starts, not 120,096 full game replays.

There were **8,741** visits to 1189, including repeated visits. Of those, 7,634 had positive speed across 15 orders and 1,107 had negative speed across nine orders. Reverse every required ordinary turn with its glancing test. For negative speed compare the antipodal facing only as a direction test. Equal travel direction does not imply equal actions or pickup.

| Reference after 1189 | Positive yaw | Negative counterpart | Orders passing with any entry, positive / negative | Required entry yaw on either survivor |
| --- | ---: | ---: | ---: | ---: |
| [3690 position](joint-landing.md) | −14033 | +18735 | 2 / 0 | +8241 |
| [Even yaw](../instrumentation/even-1189/README.md) | −14096 | +18672 | 2 / 0 | +8304 |
| [1041 transfer](../instrumentation/fast-reset/exit1041.md) | −14322 | +18446 | 2 / 0 | +8530 |
| [Kieran’s line](t11-routes.md) | −13916 | +18852 | 2 / 0 | +8124 |

Expanding each goal to all 16 facings sharing its sine lookup leaves the same two survivors. Both start **1135 → 1007 → 1204 → 1015 → 1200 → 1018 → 1199 → 1026 → 1196**, then **1031 or 1027 → 1184 → 1034 → 1189**. The controller examples enter at yaw zero. Of the 3,426 projected visits in these two orders, all exit at −5792. Their fastest positive speeds are +300.314 and +297.483. Batch0-4828 via 1027 reaches X 1888.762085, Z −5820.075195 on sample 3690, 1.072 units from the target. The 1031 route in joint-3690 reaches the exact reference position at +297.581299. The [known success](joint-landing.md) there used **+312.692139 and −14033** with inherited A. That speed is specific to the prepared comparison.

### One movement change between turns

The [interactive screen](wall-ranges.js) keeps the projected starting facing, order and speed sign. It works backward through the remaining turns at every internal gap and compares the required facing with the original prefix. A negative-speed ordinary walk can change facing by at most 2048. The corresponding positive walk caps forward speed at 48 before slope effects. The slide test uses the JP/US arctangent table and preserves sign. The airborne butt-slide test allows 512 plus two units of numerical tolerance. These are necessary angle checks. Air steering without a facing change, a sidestep reset, a changed wall order or a different speed sign requires another test.

Of **498** distinct order, sign and projected yaw combinations, zero give the exact −14033 direction directly. **38** pass the negative walk test across three orders. Of those, **31** also pass the slide vector and airborne bounds across two orders. The controller replay of each original approach confirms its starting point for further work. It does not supply the missing action.

| JP example | Selected turns | Sample | Actual speed | Actual yaw | Yaw gap |
| --- | --- | ---: | ---: | ---: | ---: |
| batch2-1181 | 1055 → 1014 → 1200, then twice through 1042 and 1189 | 3702 | +283.099 | −13643 | 390 |
| batch2-2927 | Same order, faster | 3702 | +285.823 | −13641 | 392 |
| batch10-6916 | 1056 → 1014 → 1199, then twice through 1042 and 1189 | 3703 | +285.784 | −13618 | 415 |
| batch1-243 | 1205 → 1014 → 1202 → 1010 → 1198 → 1027 → 1194 → 1038 → 1190 → 1042 → 1189 | 3709 | +279.884 | −12092 | 1941 |

**The 770 boundary.** Both repeated returns begin 770 → 779 → 770 → 1128. Next comes 1209 → 1055 → 1014 → 1200 or 1210 → 1056 → 1014 → 1199. Both finish 1190 → 1042 → 1189 → 1042 → 1189. [Yaw1201.twice_checked](../proofs/Yaw1201.v) checks both lists of normals using generated JP and US geometry from the last 770 onward. Regardless of earlier steering, these ordinary turns exclude final facings **−24567 through −13644** and **+8200 through +19123**. With modeled edits after that 770 turn, reaching −14033 needs combined allowance at least 390, charging 2048 per ordinary walk and 512 per slide. This bounds a budget, without asserting that a particular movement is available.

Incoming yaw −5463 at the last 770 gives exactly −13643. Working backward from −14033 would require leaving 770 at −27695, a difference of 11311 from normal −16384. The wall would glance. The controller reaches −27305, exactly 10921 away. For batch2-1181 only the gap **after 1055 and before 1014** admits a sign-preserving ground slide vector for this exact goal in the single-change test. At sample 3665 the actual speed is −320.098602 and facing −13005. The table contains vector +20153 for a +390 adjustment. Executing a slide there and retaining speed are unresolved. Another grounded update can consume the stored slide cap. The [Rocq boundary](../proofs/MainTheorem.v) includes the exclusion, not the controller search.

**Controller access.** The [movement comparison](../instrumentation/fast-reset/heading_windows.py) tests the 30 [input alternatives](../instrumentation/fast-reset/controller_transitions.py) on the four repeated-return examples 1181, 2927, 5570 and 6916 plus 243 and 4828. These include neutral input, camera and C-up timing, B with C-up, walking, braking with B, slide steering and rollouts. In the four start windows around C-up, 529 of 720 trials per A history change facing within eight updates. With inherited A, 114 change motion and still have scalar speed magnitude at least 300 at the end of the window. With A up, 104 do. Starting two polls after C-up through the selected turn, **none of 13,920 substitutions per A history** changed motion, action or the two monitored camera indicators during the next eight updates. This does not rule out longer schedules. For example, during a jump kick on another approach the velocity heading changes +26606 → +26569 on 3627 with facing fixed at −6144.

**Shortening the trip.** Remove one contiguous, positive even number of internal turns from each inherited-A positive visit, retaining the observed prefix. Of 566 trials, 290 pass the remaining ordinary guards. A candidate only 42 units off would need to go directly from 1027 to 1190 on a1205. The unchanged velocity ray misses even the XZ bounding rectangle of 1190 expanded by 100 on every side. Just 50 candidates pass this first-leg test and the closest yaw is still 1501 away. This heuristic ignores height, intervening pushes and later geometry. The output is in `shortcuts.csv`.

**Next search.** Prioritize a different middle section of the two 1135 routes. Keep the actual early turns and require both speed and position near 1189. Repeating the 1042 circuit gets close in yaw but uses six more updates between the two visits and still needs steering. Changing only the initial stick while keeping those repeated turns cannot reach any of the four references. A direct solution, another T11 exit and an impossibility result all remain open.

## Working backward from floor 1509

The [bidirectional calculator](bidirectional.md) now tests this comparison against actual JP prefixes, including movement changes. [Rocq](../proofs/Bidirectional.v) checks the one- and two-turn exclusions below.

The [assisted finish](../instrumentation/fast-reset/front1191.md) uses X 1221.522, Z −5667.026, speed +316.587463 and facing −14032 through −14017 with A held. Use that as a comparison, **not** a universal requirement. Consider a last turn on 1190 and two ordinary unit losses after the turn. With no extra turn or steering, the required speed immediately after 1190 would be +318.587463. Its normal is −10825, so the incoming facing must be −7633 through −7618. The speed immediately *before* the turning update would be −319.587463.

The [controller line](../instrumentation/fast-reset/input1191.md) instead leaves 1190 at +297.171204 facing −6647, consistent with incoming facing −15003. Two moves later it reaches 1509 at +295.171204, X 1403.340, Z −5583.619. That is 21.416 short in speed, 181.818 farther east and 83.407 farther along +Z. The next turn at 1042 gives −294.171204 facing −11561. There is no independent speed boost from reflecting. The speed figures here use the unit decrement in this high-speed deceleration branch.

**Can a different wall fix the angle?** Inverting all 16 working yaws on all 606 wall triangles gives 5,312 allowed wall and yaw combinations on 332 triangles. Start at the actual −6647 after 1190. No single ordinary turn produces a target angle. Eight ordered pairs do, all through +2819 to −14027. The first turn would use 913, 923, 1053 or 1054, then 824 or 828. The second wall starts at Y +3154. Even the highest vertex on 1509 is at −2257. These pairs cannot supply a local two-turn correction on the lower road. This is a finite angle check. Additional turns, different approach angles, movement changes and other finishes remain open.

Reproduce in Python from the PSS `docs` directory with the current Rocq wall table. Index each possible final wall by its required input, then look up the output of each possible first wall. On one local run the two stages took about 9.5 and 1.4 milliseconds respectively. This excludes loading the table, simulating motion and verifying controller access.

```python
import runpy, time
from collections import defaultdict
from wall_geometry import read_mesh
calc = runpy.run_path('wall-ranges.py')
turn = calc['turn']
walls = calc['base']['read_table']()
mesh = read_mesh()
target = range(-14032, -14016)
start = -6647
t0 = time.perf_counter()
need = defaultdict(list)
for j, (n, *_) in walls.items():
    for y in target:
        h = turn(y, n)
        if h is not None:
            assert turn(h, n) == y
            need[h].append((j, y))
t1 = time.perf_counter()
pairs = [(i,j,h,y) for i, (n,*_) in walls.items()
         if (h := turn(start, n)) is not None for j,y in need.get(h, ())]
t2 = time.perf_counter()
assert len(walls) == 606 and not need.get(start)
assert len({j for rows in need.values() for j,_ in rows}) == 332
assert sum(map(len, need.values())) == 5312
assert set(pairs) == {(i,j,2819,-14027)
                      for i in (913,923,1053,1054) for j in (824,828)}
print(pairs)
print('ms',1000*(t1-t0),1000*(t2-t1))
print(min(p[1] for _,j,_,_ in pairs for p in mesh[j][-1]),max(p[1] for p in mesh[1509][-1]))
print('1190',sorted(h for h,rows in need.items() if any(j==1190 for j,y in rows)))
```

## Reproduction

Use the [guide](guide.md) variables and the existing PSS pipeline for the wall table. From the workspace in PowerShell run the following. The archived starts are optional for the JP and wall tabs.

```powershell
$study = "$pss/instrumentation/fast-reset"
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/heading_replays.py" $movie
& $python -B "$study/heading_windows.py" $movie
python -B "$pss/docs/wall-ranges.py"
```

For the projected orders use the bank and aim files from [the bend study](bend1200.md) and the same geometry directory. In Ubuntu-24.04 from the workspace run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$study/bend1200.cpp" -o build/pss-tyler/bend1200/located
cd build/pss-tyler/corner-study
cat ../bend1200/bank ../bend1200/aim | ../bend1200/located positions > ../wall-ranges/turns
```

Then from the original PowerShell session run

```powershell
python -B "$pss/docs/wall-ranges.py" --projections
python -B "$pss/docs/wall-orders.py"
node "$pss/docs/check-wall-ranges.cjs"
```

The tracked CSV and JSON are snapshots of `walls.csv` and `orders.json` in the output directory. The [tests](check-wall-ranges.cjs) enumerate all 65,536 facings per distinct normal, check both velocity signs, reject mismatched JP angle pairs and exercise the offline page. The PSS pipeline audit passed for `pss_speed_boundary` and `yaw1201_checked` with 61 modules in the main closure. The finite replay, range enumeration and deletion screens add no global Rocq claim.

# Can a fast return feed the second T11 reset?

**Follow-up.** The [whole-rail bounce comparison](rail-wide.md), [six action tests](rail-actions.md) and [two separate bounces](rail-chain.md) extend the original landing check below. The one-bounce exclusion now covers the whole of 1033 at the recorded exit heading.

The idea is to skip the landing on 1510. Mario needs to land in a butt slide on 1033 and take off again immediately. We tried two ways to give him more room. We let the first slide travel across several ground quarters before takeoff. We also allowed him to land **anywhere on 1033** if he could still leave fast enough in the right direction.

**We can set aside this direct transfer from the archived returns.** The strongest check puts the exit at **+300.559 or less** at the required facing. The recorded second reset uses **+302.046539**. Even allowing the exit 8.4375° of error in either direction keeps the ceiling below +302. These ceilings are deliberately generous. They are not achieved speeds or a global minimum for collecting the star.

**An intermediate rebound also fails for the [known landing box](#can-a-first-bounce-buy-the-missing-steering-time).** The closest pair of rebound cuboids is separated by at least 608.65 units along Z. The rebound result is narrower than the first test, which covered the whole rail.

This investigation uses the [archive of controller approaches](join1033.md) and works backward from the velocity needed for the second reset. The tests read the mesh, trigonometric tables and archived return records. No new gameplay state was supplied. No emulator was run. The projected positions after each recorded start are calculator results. They do not establish controller access to each position or a switch into sliding.

Credit for T11 goes to nim, for the original recordings and opening inputs to Kieran, and for the cuboid approach to BBMaths.

## What counts as a direct transfer?

1. Use each of the 402,571 [return records](../instrumentation/fast-reset/return_bank.h). Continue first-person deceleration to sample 3795, a drop, an interruption or prior speed magnitude below 240. This gives 27,125,855 ground endpoints. Related input histories can revisit the same point.
2. Grant an immediate change to butt slide at any endpoint. Keep the facing and the stored vector rebuilt from signed speed. Even allow a perpendicular component of up to 10 either way, as in ordinary freefall steering. Recheck the ground under Mario after the two body wall queries. Allow up to 512 units of ground turn and departure on any of the four quarters.
3. Start with zero vertical speed. Use one uninterrupted high-speed airborne butt slide. Allow any horizontal wall pushes, freely varying stick and any touchdown quarter. There is **no** intervening bounce, additional lift, movement cancellation, forced facing change or change of action. Ignore the timer and horizontal distance when comparing speed and turn. These relaxations favor a solution.
4. For the wider exit test, require the next slide to use the slope of 1033 and leave in that same update. Allow every ordinary stick, any stored slide yaw and another 512 units of facing change. An intervening body push that selects a different slope is outside this exit test.

In the source, `act_decelerating` checks the first-person request and slide eligibility. `ACT_BEGIN_SLIDING` chooses the sliding action. `update_sliding` and `update_sliding_angle` in `mario_actions_moving.c` rotate the stored vector, apply slope and friction and turn the facing. The displayed speed can stay large on the first movement even when the stored vector has already been capped. `update_air_with_turn` in `mario_actions_airborne.c` rebuilds both horizontal components from speed and facing each tick. A second consecutive ordinary ground slide with a capped vector on 1033 already [stays below +106](join1033.md#why-a-last-stick-change-cannot-repair-the-slow-arrival) under its own hypotheses.

## Why speed and steering cannot be spent twice

Steering hard to the side costs forward acceleration. A full-forward stick and a full-sideways stick would need more than one stick's worth of input in the same update. Splitting the turn between many updates helps, but the total is still limited.

[RailTurn.v](../proofs/RailTurn.v) proves a bound on the sum of the sideways and forward inputs for both the JP and US direction tables. For n ordinary air movements, the squared length of that sum is at most 1.000001 n². If T is a lower bound on the yaw change still needed **after** the first ground turn, put

```text
A = max(0, 100 T − 101 n) / 51200
landing speed ≤ launch ceiling − 1.347 n + 1.5 sqrt(1.000001 n² − A²)
```

The proof uses the binary32 speed step and the yaw error allowance of 1.01 per movement in `RorySteering.tick`. It requires an ordinary intended magnitude in [0,1] and speed in [36,512] entering each step. The checked rejection test for +301.08 clears the denominator and compares integers. The calculator uses a 128-bit integer square comparison and rounds the speed allowance **up** to thousandths. It also checks the independent turn limit of 513 per movement.

The [first comparison](../instrumentation/fast-reset/rail1033_ground.txt) tests the [known landing](twin-cuboids.md) at Y −2347.314453 and +301.08 or faster. It allows yaw −13863 ±15, enclosing the entire −13872 through −13857 bin. It places no restriction on X or Z.

| Filter | Count |
|---|---:|
| Endpoints with at least one compatible height and turn window | 2,935,524 |
| Positive endpoint and flight-length pairs | 13,943,169 |
| Negative endpoint and flight-length pairs | 11,147,459 |
| Pairs passing the speed test | 0 |

The largest ceiling is **+300.025**. Even granting all three extra ground quarters, one or two air movements allow at most +294.479 or +294.632. Widening the angle around −13863 still excludes +301.08 through ±868. At ±869, yaw −12994 first passes the scalar test. It comes from `side1026/walk`, zero-based row 3548, sample 3690, on 1513. The proposed 16 air movements would need a large gain in ground height. Passing that one test gives no trajectory.

## Let Mario land anywhere on 1033

The recorded second takeoff is +302.046539 facing −13810. Test the easier goal of **+302** at that facing. Drop the landing velocity, position, stored yaw, camera and next-position requirements. Across all 18,606 integer X/Z cells covered by the triangle, its height is within [−2358, −2266]. The facing immediately before takeoff must be between −14322 and −13298.

Grant each previous ground quarter up to 79 units of rise and 100 of descent. In this broad test 3,202,175 endpoints pass the height and turn screen. The best landing ceiling is +300.743. That still leaves the slope of 1033 to consider. Its acceleration points toward negative X **and negative Z** while the required flight has positive Z. Adding the whole slope magnitude to Mario's speed would give him too much credit. Keeping the landing speeds and slope gains in the same yaw ranges gives an exit ceiling of **+301.973**. This already misses +302 without testing where on the road a drop can occur.

## Where can the first slide actually leave the road?

The [ground-quarter calculator](../instrumentation/fast-reset/rail1033_edge.cpp) adds two restrictions. It uses the **direction** of the first slope and checks the ground quarters against the mesh. Here is the result after both checks.

| Target | Required by the recorded path | Upper bound for the direct transfers |
|---|---:|---:|
| Touchdown in the −13872 through −13857 facing bin | +301.093201 | **+298.165** |
| Immediate takeoff facing −13810 | +302.046539 | **+300.559** |
| Immediate takeoff anywhere from −15346 through −12274 | Test +302 or more | **+301.900** |

The third line gives the exit 1,536 yaw units (8.4375°) either way. Since the last slide can turn by another 512, the [table](../instrumentation/fast-reset/rail1033_edge.txt) covers **4,097** landing facings from −15858 through −11762. The calculations intentionally allow more headings than the exact target in each 128-unit group. The upper bounds include the whole group even at an endpoint.

Here is how to read the table. The calculator retains +297 as an upper bound for a group when no larger value survives the first tests. Of 219,237 positive endpoints needing a closer ground check, 157,971 still admit a possible drop on at least one quarter. This includes uncertainties. No wall-list overflow occurred. The table counts endpoint and duration pairs whose upper limit still exceeds +297. An entry does not say that any of them can actually travel to the rail.

The same approach on 1513 sets the high end near the desired heading. At sample 3690 the projection is (2060.048, −2228.728, −5464.052), speed +298.884, facing −9716. The broad speed calculation gives it 16 air movements. The terrain check reduces the ceiling-setting case to 12. The extra movements mattered because they allowed Mario to spread out the turn. The [quarter log](../instrumentation/fast-reset/rail1033_edge.txt) explains the obstruction. Even with generous rounding, 16 air movements require departure at Y −2028 or higher. Mario would have to climb more than 200 units first. The highest possible takeoff on these four ground quarters is Y −2228.728, right where he began. The following quarters run downhill.

### How the ground cuboids work

* Requery the body walls at offset 60 and radius 50, then offset 30 and radius 24. Use the resulting floor for the acceleration and first ground step even if that floor is far below Mario.
* Start with each speed component from the endpoint facing, allowing a perpendicular speed of ±10. Enclose the sequential stick update, normalization, 5 through 10 slope multipliers and loss. Use the current support's normal Y for each quarter. Apply the lower and upper wall queries in game order. Within each query every triangle tests the uncorrected point. Keep alternative pushes whenever an interval is undecided.
* To rule out a drop, the first available support must cover **every** integer column in all intersected 32 by 32 tiles. Require the entire height range from 99 below Mario to 76 above, with the floor inside that band. Otherwise keep the current height as a possible departure. For another grounded quarter union every possible support overlapping the position and the height interval from 100.01 below to 79.01 above. Use the new range of normals. A missing floor cannot create an ordinary supported next quarter.
* For a departure compare the retained heights with [−2463 + D + h, −2259 + D + 4h] as defined below. Ignore subsequent horizontal displacement. Even a wall that supplied every missing unit of sideways travel would still leave the speed and heading restrictions.
* For the first slope let d be the dot product of the two table directions for facing and downhill. The added component along travel is at most max(0, g (d + 0.111)). The extra perpendicular speed changes the unit direction by less than 0.043. Before normalization the rotation changes the vector by at most 0.0526 of its norm. The change in length contributes under 0.002 more. The remaining allowance covers rounding and table norms. The quadratic remainder is at most g²/450 since s ≥ 239 and g ≤ 10.01. Take the smaller of that upper estimate including the remainder and the entire grade. This preserves the 0.250 margin below.

## How many wall contacts does the landing need?

This is a **separate** calculation. It applies beyond the return archive but has a narrower target. Use the [land1033 position cuboid](../instrumentation/fast-reset/t11-cuboids.csv), +301.08 through +301.11 and facing −13872 through −13857. Count queries after the last lift, which can be a drop with zero vertical velocity or a rebound at up to +37.5. A query with several wall triangles counts once. Body checks at the start of an air movement count too. Ground pushes on the takeoff quarter are free.

[RailWindow.v](../proofs/RailWindow.v) gives a stopping point. Write P = 2X − Z. If the last k airborne quarters move without any horizontal correction, the point at their beginning must satisfy

```text
P > 7160 + k (1243 − 7k) / 8.
```

For ordinary high-speed air turns over up to 35 movements, Rocq proves this from the JP and US angle tables and binary32 quarter steps. It includes partial last updates and a slightly wider speed and position box. At 26 through 140 quarters P must exceed 10550. At 30 through 140 it must exceed 10950. An earlier [support bound](twin1510.md#why-the-longer-flights-run-out-of-road) comes from the actual triangles. The **calculator** rechecks that the wall queries at radii 24 and 50 cannot deliver P above 10550 for probe heights −3900 to +700. Even an extra ground quarter moving 130 on each axis can add only 390. These limits apply at the lift or just after a hit, wherever it occurs in an update.

The previous [last twelve quarters](join1033.md#which-wall-pushes-matter) already ruled out zero hits and either late query in isolation. The [new inverse search](../instrumentation/fast-reset/rail1033_last.cpp) fills in quarters 13 through 25. It splits the last quarter of the update, the snap depth up to 30.51, the air duration and the upward velocity into cuboids. It permits extra contacts where the triangle tests are ambiguous. It discards a clear flight segment if a contact or landing is compulsory. At 36 or more air movements the last six are at terminal velocity, and the timer requires nearby support. The same checks prevent an even longer clear segment there.

| Touchdown quarter | Compatible combinations to test with a single hit | Smallest lower bound on P at lift |
|---|---:|---:|
| 1 | 3,478 | 11,189.32 |
| 2 | 3,945 | 11,266.49 |
| 3 | 3,189 | 11,443.20 |
| 4 | 2,037 | 11,621.94 |

The [12,649 tests](../instrumentation/fast-reset/rail1033_last.txt) all need a point past the end of the road. That rules out a single query anywhere in this model. With **two or more** hits the middle of the flight is free to change. These are the remaining possibilities for the last nonempty query, before testing whether earlier hits can feed it.

| Clear quarters after the last hit | Possible last query |
|---|---|
| 1 | Lower air probe, wall 1034 |
| 3 | Lower air probe, 1034 with 1038. Requires touchdown quarter 1 or 2 and some rise |
| 13 | First and last reported triangles 1189 and 1190 |
| 14–15 | 1189, 1190, or the pair |
| 16 | Also 975, depending on the touchdown quarter |
| 17–19 | 975 |

The height and wall conclusions assume [ordinary in-bounds movement](twin1510.md#limits), a live static support at lift, an unwrapped timer, room overhead and ordinary gravity. A hit that changes action or heading, a canceled quarter, a different source of lift or a different landing cuboid needs a separate argument. None of these remaining cases is a demonstrated route.

## Can a first bounce buy the missing steering time?

A rebound differs from a relaunch. Here Mario hits a sufficiently flat floor while descending, rises again in the **same** airborne butt slide, then lands on 1033 having already used the bounce. Steering continues. The timer keeps counting.

This test targets the known landing box, speed +301.08 through +301.11 and the usual facing bin. It starts with the same projections and the same first ground slide as the direct check. No starting position is supplied. The wider whole-rail exit test above applies only to the uninterrupted approach.

**Which times are possible?** Count f air movements from takeoff through the first floor contact. Count n more through the landing on 1033. Let q be that landing's quarter. The first floor contact can be on any quarter. In the source, `perform_air_step` applies gravity before `act_butt_slide_air` halves and reverses the vertical speed. A drop starting with zero vertical velocity therefore rises from the bounce with speed min(2f, 37.5). The required normal Y is at least 0.9848077.

For the second leg the signed drop per quarter on movement i is min(18.75, i − 1 − min(f/2, 9.375)). Sum four quarters for each complete movement and q for the last one. Add this to the final rail height. Allow from 32 below to one above that result for the bounce floor. This includes the [30.5 snap limit](join1033.md#which-wall-pushes-matter) and rounding. For the first leg add the fall from rest with any last quarter and grant an upward snap of 81.

An extra test sharpens the launch cuboids before comparing the timings. Where a 32 by 32 tile still permits a drop, examine the actual truncated X/Z columns in the smaller cuboid. For each column, find the first floor the game can select at the **lowest** possible Y. That floor stays eligible as Y increases. Any earlier floor that becomes eligible must be higher. If that first floor at the low end supports even the **highest** Y within the 100-unit allowance in every column, the quarter cannot launch Mario. Keep uncertain or unusually large boxes.

The [calculator](../instrumentation/fast-reset/rail1033_bounce.cpp) covers the full possible duration under these conditions. Even three uphill ground quarters leave all archive launches below Y −325. That bounds the first rebound below −240. The maximum rise of the second leg keeps the necessary bounce above −2600. By first-leg movement 60 Mario would already be below that range, even after a snap. At second-leg movement 70 the required bounce would be above it. Moving still longer in either case increases the discrepancy.

**Intersect timing and steering.** A bounce changes vertical velocity only. The Rocq stick inequality applies to all f + n movements together. The calculator checks that its upward-rounded allowance is nondecreasing with duration at fixed turn over the finite range used here. At every integral height crossed by a possible launch cuboid, keep the fewest movements required by any eligible archive endpoint. This grants all positions and ignores horizontal travel to the bounce. A surviving timing is only a candidate.

| Timing test | Remaining (f, n, q) combinations |
|---|---:|
| Vertical motion and highest possible departure | 5,731 |
| Enough time to steer at a compatible integer departure height | 527 |
| At least one sufficiently flat floor anywhere in PSS at a compatible height | 503 |
| Actual launch height intervals intersect | 502 |
| Backward flight cuboids intersect a possible flat tile | 207 |
| Also reachable in Z on the way to the bounce | **0** |

Before checking horizontal position, the 502 timings require **6 through 21 movements** after the bounce. In particular, a rebound four updates before landing cannot solve the transfer from this archive, even if a suitably placed floor exists.

**Check the position.** Group the remaining 502 timings by final quarter and vertical velocity. That leaves 191 distinct backward calculations. Starting at the landing box, undo the two air wall queries on every quarter and the two body queries at each movement boundary. Allow either direction of wall impact, retain all ambiguous contacts, and use the same speed and steering intervals as for the last-hit check. Reject compulsory earlier landings. When the current movement number exceeds 30, require possible floor support within 500 at the beginning of the movement. When a calculation is shared, require this only if all still-relevant histories need it. At each possible bounce check the cuboids against the static floor tiles.

**Compare the two directions of travel.** A total of 105,170 projected endpoints remain in the continuous height comparison. They all face −4196 and occur on three floors. The launch is later than the endpoint.

| Point in the approach | X interval | Y interval | Z interval |
|---|---:|---:|---:|
| Endpoint on 1518 | 1587 to 1591 | −2134 to −2127 | −4299 to −4252 |
| Endpoint on 1583 | 1499 to 1500 | −2097 to −2090 | −4020 to −3970 |
| Endpoint on 1584 | 1500 to 1515 | −2074 to −1950 | −3838 to −2853 |
| All possible takeoffs for those rows | 1372 to 2073 | −2116 to −1913 | −4080 to −2444 |

Round all intervals outwards. Give Mario even more room by starting the Z test at −4300. To finish at +301.08 in at most 61 movements he must keep at least +291 speed, even allowing 0.16 gain per update. On air movement f give him every direction within 512 + 513 f of −4196. Through movement 20 all of those directions have **positive** cosine. Every quarter carries him toward increasing Z.

Could a wall push him back far enough? The [per-bounce comparison](../instrumentation/fast-reset/rail1033_bounce.txt) grants him every helpful wall push. For each query radius r, an individual wall can move him toward negative Z by at most 2 r times the absolute Z component of its normal. Sum that allowance for all negative-Z walls in the grid cell, even when the triangles cannot all be hit. Maximize over X and all compatible Z cells. Allow 0.00005 extra per normal, 0.1 extra per query and 0.01 per movement quarter. Apply the two body queries, then both air queries in every quarter. Compare the lowest of the four resulting Z bounds with the largest Z from the backward cuboids on that bounce update.

The wall list includes every query height from −2500 to −1300. The first leg only descends. It starts below −1451, and every retained bounce floor is at least −2400. This includes the pre-snap depth with the 30 and 150 offsets. The calculator checks these conditions and that the ground search did not need any wall-list fallbacks.

**The cuboids miss by at least 608.65 units along Z.** The smallest separation occurs when the bounce is on movement seven. The incoming flight has Z ≥ −3264.347, but every compatible bounce cuboid has Z ≤ −3873. Later timings increase the gap. Across all 207 timings with a geometric candidate, the test includes 25 possible floors and excludes every intersection. That includes 1502.

This closes a single ordinary bounce into the measured landing for these projections. It does not test every way to land elsewhere on 1033 after a bounce. It also leaves other ways to launch, including a separate turn that changes facing before the first air movement. No individual trial needs to be counted as a failure of an entire route.

## Numerical margins and scope

* **First slide.** At speed magnitude s in [239,401], the norm of the facing vector plus up to 10 perpendicular is at most s + 0.212. This uses the checked squared trig norm in [0.999999,1.000001], the quarter-turn symmetry and less than 0.0004 of component error. The sequential stick update has the form x′ = x + t z, z′ = z − t x′ with |t| ≤ 0.05. Its squared norm change is t²(x² − z²) + 2t³xz + t⁴z². The magnitude is less than 0.00264 times the original squared norm before rounding. The ratio of the two lengths used in normalization is inside [0.99,1.01]. For these inputs components stay below 550 in magnitude and the denominator exceeds 198. The two squares and sum introduce less than 0.125 error, the rounded square root less than 0.000062 more. Each computed length is within 0.001. Even allowing 0.03125 for a product and 0.000123 for a division, the normalized norm stays below the old norm plus 0.005. We allocate **0.250** for perpendicular carry and all rounding combined. The broad launch ceiling adds the full grade g = 10 times the horizontal norm of the floor normal. Ground loss is between 0.85 and 1.
* **Backward speed.** Divide the pre-loss components by s. They are within 0.30 per axis of the reverse direction. The perpendicular contribution is under 0.043, the steering change after normalization under 0.16, the slope under 0.043 and rounding under 0.01. The calculator widens to 0.32. It checks the monotone arctangent table, all 4,096 direction bins and the rectangle corners, allowing 15 more yaw units and a 512 turn. The margin inside the backward half is at least 10,957. A backward start cannot supply this positive landing. Even if it crosses +36 it then gains at most 0.16 per regular air update.
* **Flight length.** For air movement n let h = min(n − 1, 18.75) be its drop per quarter and D the sum of 4h over preceding movements. The downward distance is D + h through D + 4h. Grant a 79.02 floor snap and an additional terminal quarter for a previous-floor fallback. Before the three optional ground quarters the Y window for the measured landing is [−2688 + D + h, −2042 + D + 4h]. For any cell on 1033 it is [−2699 + D + h, −1960 + D + 4h]. These rounded-out intervals include the three changes in ground height and roundoff. At 80 air movements even the wider window needs Y ≥ 2503.75. The highest endpoint has Y −563.71637. If a speed falls below +36, even a crossing from below at +40 followed by 79 gains of 0.16 cannot return to +297. For a positive launch at most 412, this same gain keeps the flight below +512.
* **Exit slope.** At the second slide use X and Z acceleration (−1.644377, −1.737788), norm below 2.4. For the direction of the rotated vector before gravity, its unit Z component is at least z = (cos(yaw) − 0.051) / 1.01. The 0.051 covers the sequential change using the updated X and rounding. For positive z, the west component is at most 1 − z²/2. Round z down and bound the projection by 1.645(1 − z²/2) − 1.737z. For each relevant yaw bin the projection ceiling d is positive. At speed v ≥ 290 the length after adding the slope is at most v + d + 2.4²/(2v), with the last term below 0.010. Allow another 0.020 for the trig, rotation, normalization and output rounding. Slower arrivals cannot make up the difference even with the entire grade. Far outside the projected bins, use 2.4 for the gain.
* **Proof boundary.** Rocq checks the cost of turning and the length of a clear suffix on the two data sets. The archive rows, interval geometry, scope of the game actions and the numerical margins for the ground slides are separate calculator and source arguments. The full path from the window and the global minimum speed remain open.

## What would change the conclusion?

A better test is to start one movement earlier and check **which actions can change the −4196 facing** on the approaches to 1518, 1583 and 1584 without losing the speed needed to land. Moving the bounce among the same 25 floors with that same facing cannot bridge the gap. Work backward from a wider range of successful exits before treating the measured landing speed as necessary.

## Reproducing the checks

Use the PSS project directory. The archive inputs are the [same local records](join1033.md#reproducing-the-checks). Ubuntu-24.04 runs the static tools. The wall check needs only the generated tables. These commands do not load a savestate.

```bash
node instrumentation/fast-reset/t11_static.js
f=instrumentation/fast-reset
for name in rail1033_last rail1033_ground rail1033_edge rail1033_bounce; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
  (cd build/t11-static && "./$name" ../../../../../build/pss-tyler/corner-study) >"build/$name.out"
  diff --strip-trailing-cr "$f/$name.txt" "build/$name.out"
done
```

Ubuntu runs the Coq 8.16.1 and CompCert 3.15 pipeline under the existing memory cap.

The final selected audit passed. All 227 modules were in the import closure of `MainTheorem`. The main boundary and `FreshSlide` each reported six permitted foundations. `RailWindow` and `RailTurn` each reported four. An earlier audit reported an unexpected `FreshSlide.checked` dependency. The result did not recur when we adjusted garbage collection and checked both the main boundary and `FreshSlide` independently. The proof sources and memory limit stayed the same. The cause is unresolved. All four saved calculator outputs matched the runs below.

```bash
OCAMLRUNPARAM=o=20,i=1048576 bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/MainTheorem.vo
OCAMLRUNPARAM=o=9,i=524288 bash pipeline/discipline-check.sh --build-timeout 900 --assumption-timeout 1800 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.FreshSlide fresh_slide_checked PSS.Proofs.RailWindow rail_window_checked PSS.Proofs.RailTurn rail_turn_checked
```

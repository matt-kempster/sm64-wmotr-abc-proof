# Can a retreat buy a higher climb?

**The global maximum remains unknown.** The highest controller replay after breaking the box reaches Y −3940.995850. A new calculation gets to **Y −3801.578613** with a different incoming velocity and facing at a position on that replay. Those changes are supplied. Only the lower height counts as a demonstrated climb.

## What we can and cannot bound

| Evidence | Highest Y or ceiling | What it covers |
| --- | ---: | --- |
| Recorded climb | −3940.995850 | Sustained butt or stomach slide after the box breaks, with inherited A |
| Local east-bend proof | −3939.062 | The [two stretches on 1067](climb-height.md#bounds-at-the-bend), with their particular entry and travel limits |
| Slow road proof | −3864.375 | Repeated attempts on either side with the 4.5 limit in the strip |
| New road proof | −3877.7995 | Arbitrarily many retreats, including faster slides, under the movement conditions below |
| Prepared wall charge | −3801.578613 | Fixed-camera calculation with a supplied start. No continuous controller replay from the box |

These ceilings apply to different sets of movements. In particular, the new proof does not impose a 4.5 limit, but it does restrict how much a wall or change of slope can help a fast slide. The prepared charge shows why this qualification matters. It gets 139.417236 above the controller record and passes Y −3815, where our [return-flight checks](climb-height.md#if-mario-gets-higher) end. Crossing that line does not settle the star pickup.

## A charge against wall 784

On floor 1404 the slope adds about 0.347 to Mario’s X velocity and 1.054 to his Z velocity before friction. If he moves almost directly into the east wall, steering can cancel most of the downhill motion. The wall keeps pushing him back onto the road, yet he can keep the sideways speed. The trick in the calculation is to hold his facing **exactly 16,384 yaw units below the slide direction**. The game leaves that particular difference alone in `update_sliding_angle`. The facing also makes the collision count as a brush, so the grounded slide keeps its velocity instead of reflecting.

Both columns start at X −5892.947754, Y −4024.189453, Z −1855.626587 on floor 1404. Compare the [recorded sample](../instrumentation/fast-reset/rail783_trace.csv) with the [prepared calculation](../instrumentation/fast-reset/hill_park.cpp).

| Property | Actual sample 6408 | Prepared start |
| --- | ---: | ---: |
| Slide X | +0.000127 | +21.998732 |
| Slide Z | −2.720883 | +0.236229 |
| Slide direction | −32768 | +16272 |
| Facing | +15587 | −112 |

The example assumes an uninterrupted butt slide and camera yaw +10240. The calculator uses the stick dead zone and normalization in `adjust_analog_stick`, the intended yaw in `update_mario_joystick_inputs`, full-strength unsquished inputs, the slide equations and four ground quarters per movement. It keeps the scalar forward speed separate from the stored vector at the cap. The calculator uses the local static collision table and checks the floor beneath Mario. It does not simulate camera motion, all action interrupts, objects or a full game update.

* **Charge for 358 updates.** The first two raw sticks are (73, 23) and (73, 25). The chosen sticks keep slide yaw at +16272. The last movement reaches 100.2763 before the stored vector is capped at 100. Mario has gained 32.711426 in height.
* **Release with (69, 40) for 14 updates, then (80, 0) for 32.** The angle changes, the brush ends and Mario reflects on wall 783 at release update 12. He crosses the road, reflects on 1129 at update 43 and reaches floor 1416 at X −6607.206055, Y −3801.578613, Z −3377.672119. That is the best point of this search, with speed magnitude 8.273326. No extra A input enters the calculation.

The [404-step trace](../instrumentation/fast-reset/hill_park_prepared.csv) gives the raw sticks and calculated movement. It is a conditional test case, not a movie. On the initial ideal-angle search the 18 sampled headings at this position each produced a stick sequence incompatible with every single fixed camera yaw under our radius-80 stick restriction. Reoptimizing over available raw pairs at each step worked for **40 of 64** tested fixed camera angles at the selected starting heading. These counts have no probability interpretation.

## Can the recorded approach start that charge?

The [entry calculator](../instrumentation/fast-reset/hill_entry.py) checks all 65,536 signed facing offsets. During ordinary sliding, facing changes by at most 512 per update, even when the slippery-wall reflection changes slide yaw. From 6408, 6704 and 6733 the minimum turn times to −112 are respectively **31, 50 and 63** updates. Each start also differs from −112 modulo 512. At least one update must snap to alignment or opposition, or another action must change facing.

The specific heading cannot simply be held from rest. For yaw +16272, the arctangent lookup uses index 11. With rounding slack, Z velocity divided by positive X velocity is between 0.01025 and 0.01124. Under the ordinary steering allowances on 1404, if incoming X velocity is at most 20.4, the next Z component exceeds 0.01124 times the next X component before friction. Common positive friction preserves the inequality. This excludes repeating this bin at that speed. It says nothing about entering it from another angle or alternating headings.

**The direct descent from 6733 runs out of room.** Mario has speed magnitude 23.296, mostly along +Z. The exact-rational calculation encloses all steering choices for 28 updates without a reflection on floors 1389, 1404 and 1409. It tracks a lower bound on Z velocity, a bound on the ratio of absolute X to Z velocity and progress along the wall, measured by Z − 0.02765 X. The normals of 783 and 784 only add progress along that axis. After 28 movements the minimum progress is 416.954. The part of the approach at X ≥ −5900 and Z ≤ −1840 allows at most 398.254. An earlier visit cannot meet the facing requirement. A later visit requires reversing some of that progress.

This calculation assumes the ordinary steering and normalization limits below, slope push magnitude at most 1.28 with absolute X at most 0.35 and Z at least 1.05, floor scale at least 0.99, and at most 0.02 lost progress per movement from rounding or corrections. The static calculator checks the slope numbers on these three faces. The travel result is a rational calculator check, separate from the Rocq proof.

The two-stick search starts with recorded motion but uses the same supplied camera heading. It tests 64 directions per phase, holding the first for 1–48 movements on the modeled floors, the second for up to 48 more. Among 78,976 trials from 6408, 183,744 from 6704 and 69,184 from 6733, none achieved the perpendicular offset in the tested entry range. We looked within two units of the radius-50 contact line on 1404 at speed magnitude at least 21 and slide yaw +15872 through +16384. These are search criteria, not proven necessities. The closest fast near-wall heading from 6704 still differed from +16272 by 8,938 units. Counts include shared prefixes.

The next question is whether a previous collision or an action change can set the facing early, before a return to 1404. A longer retreat and a different kind of wall charge also remain open.

## Why the broader ceiling is still conditional

[HillRoute](../proofs/HillRoute.v) lets any action finish a movement with squared horizontal speed at most **20 × (−3879.4 − Y)**. This includes speeds of 101 at Y −4390, 49 at −4000 and 35 at the controller peak. These numbers describe the proof’s coverage. They are neither in-game speed limits nor minimum entry speeds. At each sample we use a height h within 0.4 of the measured Y. For a slide, use the stored slide components.

Above that allowance the transition needs supported road samples, the [checked map geometry](../proofs/HillPatch.v) and the following conditions.

* Both supports satisfy the earlier integer floor tests and omit the eight raised rail faces. The starting vector has magnitude at most 101. The real slide comparison uses a normalized stick, the checked friction factor, a lateral coefficient within ±0.05001, normalization ratio from 0.998 to 1.002, per-axis error up to 0.001 and squared speed growth from normalization of at most 0.04. The squared slope push is at most 5.
* Let g be the slope push and p the attempted horizontal velocity. The displacement residual is 20 times the increase in h plus twice the dot product of g with p. Add 0.1 for rounding and subtract 0.95 times the squared slope push. This adjusted residual may be no greater than the squared speed lost between p and the stored response. For a restoration to squared speed at most 16.01, it may use the full squared magnitude of p, with the response within 0.2 of the specified contact plane and at most 0.1 velocity into it.
* Inside the two local rectangles, starting on the road side and attempting to move away at speed at least 0.17 along the normal must leave the velocity unchanged after steering, preserve separation, move each axis by no more than the absolute attempted component plus 0.01, and give a displacement residual at most 0.1.

[HillFuel](../proofs/HillFuel.v) tracks squared speed plus 20 × (h + 3879). An ordinary step cannot increase this quantity under the listed conditions. A boost back to speed four can give it a positive value. For that to happen the sampled height must fall between −3880.3 and −3878.5. The map proof checks both JP and US lists of 1,126 triangles. It confines these boosts to two rectangles. The east one is X −5786 to −5776 and Z −3000 to −2981. The west one is X −6772 to −6760 and Z −2885 to −2865.

Every steering choice in the model then moves away from that wall for the next six east or seven west updates, unless an earlier movement already returns to the general allowance. The quantity falls by at least 2.7 or 2.3 per update respectively, enough to consume the entire 16.01 boost. Repeating the argument gives **Y ≤ −3877.7995** at all modeled samples for arbitrarily many attempts. The proof does not give a trajectory attaining this value.

The [independent calculator](../instrumentation/fast-reset/hill_window.cpp) tested 936,000 east and 1,123,200 west supplied starts, totaling 13,478,400 updates. None recontacted the wall in its window. The 83 saved slide observations in three climb traces all met the general allowance. The traces are sparse. They do not verify every intermediate update.

**Where the prepared charge differs.** On charging update 190 it first exceeds the general allowance at Y −4013.333252 and speed 51.88063. With h measured on the road plane the tracked quantity rises by 28.536 in one update. Mario retains the sideways velocity that the wall prevents him from spending on displacement. This violates the ordinary response condition and explains why the ceiling cannot be presented as a universal maximum.

## Earlier low-speed result

**What does 4.5 mean?** We chose this speed cutoff to cover ordinary reflections that bring Mario back to speed 4. If a movement in the strip finishes faster than 4.5, the proof stops applying to that attempt. The game can still make the movement. In the [calculator sample](#what-happened-to-the-faster-movements), some faster movements carried Mario toward the next bend, but every one took him to a lower point on the slanted road.

Even at the conditional ceiling Mario would be 49.375 units below Y −3815, the upper end of our [earlier road and flight checks](climb-height.md#bounds-at-the-bend). A higher climb within this family therefore stays in the region covered by those checks, provided the return meets their separate movement conditions. The rail grab is still a distinct possibility.

## Three measurements of the climb

The two branches give different net gains because the two landings differ. Both replays start from the normal PSS window after the established castle setup, use Kieran’s opening and hold A without another press. The box breaks on sample 4245. The waiting star stays in the level.

| Start | Start Y | Peak sample | Peak Y | Net gain |
| --- | ---: | ---: | ---: | ---: |
| [Butt slide, landing 4457](../instrumentation/fast-reset/glance1067.csv) | −4581.456055 | 6704 | −3940.995850 | 640.460205 |
| [Stomach slide, landing 4458](../instrumentation/fast-reset/rail783_trace.csv) | −4582.698730 | 6709 | −3940.995850 | 641.702881 |
| Measured from the room floor | −4587 | Either | −3940.995850 | 646.004150 |

The first two durations are 2,247 and 2,251 updates. The difference in peak height is zero. From the same room floor, the new ceiling permits a total rise of **722.625**. Only **76.620850** separates it from the highest controller replay. Relative to the two landing heights it permits 717.081055 and 718.323730 respectively.

## Why coming back does not guarantee a better wall hit

A wall brush can push Mario back onto the road. A reflection can also restore his speed to four. A small retreat is worth considering if it lets Mario hit the next wall at a better angle.

The earlier investigation compared two bounds.

* The [local calculation on 1067](climb-height.md#bounds-at-the-bend) caps one particular two-stretch approach at −3939.062. It assumes an entry box, two travel budgets and particular floor choices. We already know that a supplied parallel alignment can escape it.
* The low-speed result looks farther up the road, from Z −2925 toward −2960. It allows a fresh attempt from either side after a retreat. It never sets a maximum number of wall contacts or attempts. The price is a looser ceiling and explicit restrictions on movement in that strip.

On the east near 1066/1067, the road under Mario is on the part of the bend that slopes away from the railing. The same problem occurs on the west near 1128/1129. The proof checks both maps and the actual table-derived slope components. The component into the nearby wall gets at most −0.6 from the slope. Steering, renormalization and rounding can add at most 0.25 on that axis under the assumptions. The velocity toward the wall therefore either falls by at least 0.33 per update or points away by at least 0.17.

The proof compares the remaining gap to the amount Mario can still move toward a wall. Sufficient separation stays sufficient on the following update. A qualifying reflection also leaves him separated. This prevents another such restoration on the same pass through the strip. Glancing contacts are allowed before separation. On leaving and coming back he gets a fresh allowance.

In parallel the proof tracks the velocity toward negative Z. The slope subtracts at least 23/16 on that axis. Under the same steering bounds Mario loses at least one unit per update or is already moving back at two or more units. Combining the two estimates gives **Z ≥ −2960** at the checked ground samples. The static floor survey gives Y ≤ −3864.5 on the triangle planes, with a further 0.125 allowance for the binary32 floor height.

## Assumptions of the low-speed proof

[ClimbRoute](../proofs/ClimbRoute.v) starts on a supported lower-road sample with Z > −2925 and Y ≤ −3101. Each ground sample uses an upward JP or US triangle passing the horizontal floor tests, with horizontal integer lookup errors below one, Y ≥ −8190 and no more than 100 units of rise per transition. The eight raised rail triangles in [ClimbRoad](../proofs/ClimbRoad.v) are excluded. Outside the strip the proof imposes no particular direction or speed except on entry.

* Each crossing into the strip ends at Z ≥ −2930.5. The stored slide vector at entry and at both ends of a strip movement has magnitude at most 4.5. This is a bound on the two slide components, not the signed forward-speed display.
* The two steering operations use the same normalized stick, the checked loss factor and the slope of the selected floor. The normalization ratio is in [0.998, 1.002]. Residual error before friction is at most 0.001 per component.
* The movement comparisons in [ClimbTrip](../proofs/ClimbTrip.v) allow loss of up to 6.5 units of clearance per poll, and forward travel beyond the computed uphill component of at most 1.35 with a possible contact or 0.2 without one. Cancellation or downhill motion can cost zero. A reflection must have a possible contact and leave inward speed at most 0.1 at a nearby wall. The exact gap, contact, no-hit displacement and rounding conditions are in [ClimbLimit](../proofs/ClimbLimit.v) and [ClimbBand](../proofs/ClimbBand.v).
* [ClimbBarrier](../proofs/ClimbBarrier.v) checks the planes of the four walls, both static lists of 1,126 triangles, and the game’s direction tables. The proof uses the generated wall restoration and slide source checks. It does not derive the per-poll conditions from every execution of the game.

A faster entry, temporary acceleration above the bound, a different impact, airborne motion, a rail grab or a change of action can take a route outside this result. The [conditional grab at sample 6569](t11-return.md) is well before the strip. The new result leaves that possibility open.

## What happened to the faster movements?

The [calculator](../instrumentation/fast-reset/climb_barrier.cpp) sampled three Z rows, ten wall distances, three starting speeds, all 4,096 direction bins, neutral and nine full-stick relative directions on each side. These are hypothetical starting positions and velocities. The scanner compares a brush and, for a last-quarter contact, a possible reflection. It does not establish which controller histories can supply them.

| One-poll test | East | West |
| --- | ---: | ---: |
| Movements | 3,686,400 | 3,686,400 |
| At least one wall push | 480,894 | 462,244 |
| Non-reflected result above 4.5 | 1,249,332 | 1,226,940 |
| Of those, moved toward negative Z | 93,978 | 0 |
| Of those above 4.5, gained actual floor height | 0 | 0 |

All 93,978 east-side cases that advanced in Z also moved sideways onto lower ground. The largest advance along negative Z was about 1.673. Even the smallest height loss in this group was about 0.017. None ended in a last-quarter contact. This is why Z alone cannot score a climb. No sampled movement contradicted the checked wall or error tests. This finite experiment cannot exclude a faster multi-poll route.

## Can Mario turn around as soon as he slips?

**Both recorded climbs lose height immediately after their peaks.** On the next update Mario slides from triangle 1412 onto 1409. Ten updates later, even the best fixed stick leaves him 5.792236 units lower. A later attempt would have to win that height back before it could improve the record.

The [JP replay check](../instrumentation/fast-reset/crest_return.py) starts from each controller peak with A still held. It tests each of the 65,536 raw stick positions, keeping it fixed for ten updates. In all 131,072 continuations Mario stayed in his original slide action, on 1409 after the first movement. The [recorded measurements](../instrumentation/fast-reset/crest_return.csv) agree on the best heights for both branches.

| After the peak | Best Y with a fixed stick | Height lost |
| --- | ---: | ---: |
| 1 update | −3941.149902 | 0.154053 |
| 5 updates | −3942.741943 | 1.746094 |
| 10 updates | −3946.788086 | 5.792236 |

[The interval calculation](../proofs/CrestMotion.v) allows the controller direction and strength to change each update. It starts at either peak with the observed slide vector (−1.325775, −0.605592). It uses the 1412 slope once, then the 1409 slope. [The local theorem](../proofs/CrestReturn.v) checks the two slope vectors against both maps and evaluates the height bounds on 1409 at the possible integer floor coordinates. Each of the ten sampled heights there is below the peak. By the tenth movement Mario has retreated over 40 units in Z and is at **Y ≤ −3945.77**, at least 4.774 units lower. The bound allows a changing stick and rounding slack. It does not predict that this exact height is attainable.

This short calculation has **no 4.5 speed cutoff**. It assumes the same ordinary steering and rounding allowances as above, with each position change equal to 98–100% of the corresponding new slide component plus at most 0.01 error in either direction. The enclosing rectangle clears the two nearby railing planes by at least 52 units where their Z ranges apply. The proof checks that 1409 passes the horizontal tests. It assumes uninterrupted sliding, without an intervening correction, action change or competing floor. A different approach to the peak or a turn farther downhill remains open.

## Can Mario climb the west wall facing the other way?

**We can get the facing, but this attempt lands too far out.** The original [west climb](west-bend.md) had Mario facing west at the wall. The ground-step code checks the angle between Mario’s facing and the wall normal. Facing away can also pass the reflection test, provided the movement actually brings Mario into contact. We tried to separate his facing from his direction of travel on the jump kick.

The [JP replay](../instrumentation/fast-reset/west_turn.py) uses the west climb through 4445, then [43 recorded controller inputs](../instrumentation/fast-reset/west_turn.csv) with inherited A. Mario hits wall 773 on 4455 and stops on 4457. After turning east he jump kicks on 4475. He lands on 778 on 4485 facing +16108, only nine yaw units from the requested +16099. His stored slide vector is (+10.8704, −9.7002), so he is still travelling east as well as uphill. At X −6593.1655 he is **225.8345 units east** of the straight west-wall contact line at X −6819. The next three butt-slide movements increase the gap. The box’s child remains present throughout.

The fixed inputs reproduce the observations through 4488. This branch never tests a sustained climb facing away from the west wall. It leaves the highest controller result and the two proof bounds unchanged. There is no new Rocq exclusion here.

## Reproduce

The selected audit passed with Coq 8.16.1 and CompCert 3.15. All 213 modules were connected to the main theorem. It used six allowed foundations. ClimbRoute and HillRoute each used four. These checks leave the movement assumptions and controller reachability to be assessed separately.

Use the established PSS project directory. Run the calculator in Ubuntu-24.04 and the proof audit in Ubuntu with the usual memory cap.

```bash
node instrumentation/fast-reset/t11_static.js
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static instrumentation/fast-reset/climb_barrier.cpp -o build/t11-static/climb_barrier
(cd build/t11-static && ./climb_barrier)
python3 -B instrumentation/fast-reset/hill_entry.py
for name in hill_window hill_park
do
  g++ -std=c++17 -O2 -ffp-contract=off -Ibuild/t11-static instrumentation/fast-reset/$name.cpp -o build/t11-static/$name
done
(cd build/t11-static && ./hill_window && ./hill_park --csv)
cmp build/t11-static/hill_park_prepared.csv instrumentation/fast-reset/hill_park_prepared.csv

OCAMLRUNPARAM=o=12,i=1048576 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 360 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.ClimbRoute climb_route_checked \
  PSS.Proofs.HillRoute hill_route_checked
```

To repeat the JP comparison with the existing Wafel runtime and movie, run this from the workspace root.

```powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$f/crest_return.py" build/pss-tyler/into1044/fast44.m64
& $jp -B "$f/west_turn.py" build/pss-tyler/into1044/fast44.m64
```

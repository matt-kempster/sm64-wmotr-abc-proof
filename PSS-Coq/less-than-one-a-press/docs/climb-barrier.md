# Can a retreat buy a higher climb?

**Mario can already climb for about 75 seconds. The question is whether he can keep gaining height at the turn.** The controller peak remains Y −3940.995850. A new conditional proof caps the low-speed road route at **Y −3864.375**, even with an unlimited number of attempts. We have no replay at that ceiling and no maximum over arbitrary actions.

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

We now have two bounds with different scopes.

* The [local calculation on 1067](climb-height.md#bounds-at-the-bend) caps one particular two-stretch approach at −3939.062. It assumes an entry box, two travel budgets and particular floor choices. We already know that a supplied parallel alignment can escape it.
* The new result looks farther up the road, from Z −2925 toward −2960. It allows a fresh attempt from either side after a retreat. It never sets a maximum number of wall contacts or attempts. The price is a looser ceiling and explicit restrictions on movement in that strip.

On the east near 1066/1067, the road under Mario is on the part of the bend that slopes away from the railing. The same problem occurs on the west near 1128/1129. The proof checks both maps and the actual table-derived slope components. The component into the nearby wall gets at most −0.6 from the slope. Steering, renormalization and rounding can add at most 0.25 on that axis under the assumptions. The velocity toward the wall therefore either falls by at least 0.33 per update or points away by at least 0.17.

The proof compares the remaining gap to the amount Mario can still move toward a wall. Sufficient separation stays sufficient on the following update. A qualifying reflection also leaves him separated. This prevents another such restoration on the same pass through the strip. Glancing contacts are allowed before separation. On leaving and coming back he gets a fresh allowance.

In parallel the proof tracks the velocity toward negative Z. The slope subtracts at least 23/16 on that axis. Under the same steering bounds Mario loses at least one unit per update or is already moving back at two or more units. Combining the two estimates gives **Z ≥ −2960** at the checked ground samples. The static floor survey gives Y ≤ −3864.5 on the triangle planes, with a further 0.125 allowance for the binary32 floor height.

## Precisely what the proof assumes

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

The selected audit passed with Coq 8.16.1 and CompCert 3.15. All 210 modules were connected to the main theorem. It used six allowed foundations, and the two local results each used four. These checks leave the movement assumptions and controller reachability to be assessed separately.

Use the established PSS project directory. Run the calculator in Ubuntu-24.04 and the proof audit in Ubuntu with the usual memory cap.

```bash
node instrumentation/fast-reset/t11_static.js
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static instrumentation/fast-reset/climb_barrier.cpp -o build/t11-static/climb_barrier
(cd build/t11-static && ./climb_barrier)
OCAMLRUNPARAM=o=12,i=1048576 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 360 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.ClimbRoute climb_route_checked \
  PSS.Proofs.CrestReturn crest_return_checked
```

To repeat the JP comparison with the existing Wafel runtime and movie, run this from the workspace root.

```powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$f/crest_return.py" build/pss-tyler/into1044/fast44.m64
& $jp -B "$f/west_turn.py" build/pss-tyler/into1044/fast44.m64
```

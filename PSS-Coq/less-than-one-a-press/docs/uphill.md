# Can Mario punch back up the slide?

**Mario can climb 640.390 units after breaking the box.** A single jump kick followed by repeated wall contacts carries him to the turn from 783 to 1067. His star is still waiting when he rolls back. The controller routes use the established castle setup and Kieran’s opening. From the PSS entry onward they use only controller inputs, with A already held. Continuing to the top and collecting the star on a return visit remain open.

## Turning the corner on 1409

The earlier butt slide lost the wall just as Mario reached 1409. The change that fixed it happens **142 updates earlier**, at the end of floor 1389. On sample 6408, aim the raw stick at (−113, −77). Mario misses the wall for one update. That puts him at yaw +15587 instead of +16099 as the alternating contacts start. On 6549 and 6550, use (−119, −21) and (−116, +35). Mario reaches 1409 facing +16099 with slide yaw +32483. He is looking directly into the wall while travelling along it.

With (64, 121) through 6598 and (17, 66) from 6599 through 6698, Mario holds the alignment across 784 and 783. The lighter input changes how far he moves on each quarter-step. It times the first contact with 1067 for the fourth quarter, the one that decides the final wall result. A small timing difference can move that hit to the third quarter, leaving no final hit. The earlier straight climb and the first bend are described below.

| Sample | Wall contacts in order | Stored slide X, Z | Result |
| --- | --- | --- | --- |
| 6550 | 784 four times | +0.110, −3.998 | Start the sustained climb on 1409 |
| 6574 | 783 four times | +0.110, −3.998 | Same direction on the adjoining triangle |
| 6699 | 783 three times, then 1067 | +1.716, −3.613 | First hit on the new wall |
| 6700 | 1067 four times | 0, −4 | The second reflection removes the eastward component |
| 6701 | None | −0.209, −2.895 | Mario starts separating from the wall |
| 6703 | None | −0.519, −0.695 | Highest observed point at (−5873.668, −3941.066, −2619.040) |
| 6704 | None | −0.714, +0.401 | Movement reverses downhill |

The climb lasts 2,246 uphill updates from the landing on 4457. The new peak is 47.469 higher than the first two recorded approaches. It is the best result from the tested inputs, including 18,144 five-update continuations on the chosen approach. We have no proof that this is the highest point achievable.

**Why it stops.** Wall 1067 runs east by 137 for every 563 units uphill along Z. Wall 783 moves east by just 23 for every 832. The [stick check](../instrumentation/fast-reset/bend_sticks.py) tries all 65,536 raw stick pairs from each of two fixed states in the JP model, with A held and other buttons up. From the recorded 6699 state every pair keeps the final wall on 6700, but at best leaves +0.018408 stored X. From the recorded 6700 state **zero** pairs keep the final wall on 6701. Even the best X is −0.008760. These are [two separate scans](../instrumentation/fast-reset/bend_sticks.csv), so the second result applies to the recorded reflection, not every outcome of the first scan. A different approach to 1067 or an action change before it remains open.

**Video check.** The local `build/pss-tyler/uphill-film/PSS-Wall-Climb.mp4` plays continuously at 30 fps with game audio and an input overlay. It starts with the existing JP level-select setup for the course entry. The opening footage is shared with the previous T11 pass. Overlapping captures match at the joins. On the final JP emulator pass, action, X/Y/Z, facing and signed speed agree with the model for all 6,700 samples from 34 through 6733. The floor, wall, slide-vector and star observations come from the matched JP model. The silent `PSS-Bend-Detail.mp4` plays the last bend at 1/15 speed.

## Where the B press helps

We follow the [first visit](two-visits.md) through sample 4410. The box breaks on 4245 and its own star becomes tangible on 4356. The old exit dives uphill on 4435 and rolls back after reaching Z 2785.413. On this branch Mario keeps walking, turns right on the flat and faces the wall. On 4447 he presses B with the stick centered and A already held. This gives a jump kick. The same B input with A released gives a moving punch.

Ten airborne stick inputs steer Mario along the wall. He hits wall 758 on 4456, losing his forward speed. When he lands on 4457 the forward speed still reads zero, yet the stored slide velocity is (0, −10). That difference gets the climb started.

| Sample | What the stomach slide does | Floor | Y | Z |
| --- | --- | ---: | ---: | ---: |
| 4457 | Lands against the wall at X −5895 | 782 | −4579.831 | 3992.230 |
| 4458 | Starts sliding uphill | 782 | −4578.971 | 3983.403 |
| 4461 | First recorded restoration to (0, −4) | 782 | −4577.441 | 3967.837 |
| 6385 | Ends 1,928 movements with the stick centered | 1410 | −4034.567 | −1772.899 |
| 6389 | Farthest point if we **keep** the stick centered | 1389 | −4033.744 | −1780.958 |
| 6569 | With steering **from 6386** instead, reaches the next change of slope | 1409 | −3988.536 | −2194.577 |

The steered run advances uphill on all 2,112 sliding updates, gaining 591.295 in height and covering 6,186.807 along Z. The path follows floors 782 → 1659 → 1658 → 1585 → 1417 → 1410 → 1389 → 1404 → 1409. Adding a B tap on every other sliding update gives identical recorded actions, positions, velocities, yaws, floors, contacts and star events.

## Why it keeps moving

In `src/game/mario_actions_moving.c`, `update_sliding_angle` leaves one exact difference alone. Mario faces +16384, his slide points −32768 and the signed difference is −16384. He can face into the wall while moving parallel to it. The game continues reporting contact with walls 758 and 770 at X −5895. The slope and friction slow him to around three units of forward speed per update. On a slippery wall hit, `common_slide_action` multiplies the sliding speed by 0.9 and raises it to **at least four**. Reflecting a velocity parallel to the straight wall leaves it pointing uphill. That restores the stored velocity for the next update, over and over.

At wall 784 the alignment changes. Neutral steering loses contact and Mario slips back. Alternating the stick gives 184 more uphill updates, with facing alternating between +15872 and +16384 and contact renewed on alternating updates. The last sample is at X −5883.503, with stored velocity (−0.202399, −3.994876). Here even full lateral steering contributes only about +0.199744 to X. The slope on 1409 also pushes Mario away from the wall. The tested continuation turns back around Z −2199.7.

A second approach changes the landing facing by just 285 yaw units (1.57°) to +16099. It starts a **butt slide** on 4458 and needs steering on the straight. It reaches 1404 on 6408 and 1409 on 6550, after 2,093 uphill sliding updates. It ends at (−5883.660, −3988.536, −2194.500), with stored velocity (−0.075075, −2.919905) and no wall contact that update. The steering bound for the first run does not apply to this different vector.

## What about repeated punching?

On the dry inclines here, `mario.c` sets `INPUT_ABOVE_SLIDE`. Because PSS uses slide terrain, `should_begin_sliding` accepts that flag even facing uphill. Walking, crawling and moving punch check for sliding before their useful attack transitions. Stationary punching also exits on the flag in `mario_actions_object.c`. Dive and stomach slide require the flag to be clear for a B rollout. The ordinary butt-slide jump needs a fresh A press. First-person deceleration can defer the slide test while losing speed, but also skips the attack check. Releasing first person restores the slide check before the attack. This explains why the ordinary repeated-punch plan fails on this continuous slope. Other action sequences, flatter ground and other wall alignments remain open.

## What the evidence covers

[Uphill.v](../proofs/Uphill.v) checks the 0.9 and minimum-four calculation in both JP and US generated Clight, the straight-wall angles and the neutral slide arithmetic on seven triangles (including neighboring 778). It also checks the transverse slope term on 1409 and proves the first run's next X steering operation stays negative for every normalized stick magnitude and lateral sine. These checks assume the specified incoming velocities. They do not establish continued contact, a universal obstruction at 1409 or an unlimited climb. The controller evidence is JP only.

For the recorded 6700 vector (0, −4), the new `bend_ok` proof covers both components of the stick rotation, renormalization, slope and friction. Floor 1409 contributes about −0.209189 to X. For every input in the normalized stick bounds, the resulting X velocity before any new wall correction is strictly negative. This explains why changing the stick on 6701 cannot accelerate Mario toward the receding wall. The proof takes the vector and ordinary slide calculation as inputs. It does not assert that all 6700 vectors equal (0, −4).

The [interval calculator](../instrumentation/fast-reset/bend_clearance.py) also screens the range covering **all** tested 6700 vectors from the fixed 6699 state, including the slightly positive ones. With the ordinary 1409 slide, loss in [0.95, 1.01], slope contributions in [−0.210, −0.207] and [1.10, 1.11], ground normal Y in [0.98, 1] and no intervening correction, it bounds the next X velocity above by +0.019621 while Z is at most −2.543. The minimum estimated distance to the 1066/1067 plane is 50.116 at the first quarter-step and 50.540 at the fourth, outside the 50-unit contact radius. Those are the only static wall candidates in the checked window. This wider exclusion is a conditional calculation, separate from the Rocq result. The most useful change is at or before the **first** 1067 hit, aiming to come off the second reflection with more eastward velocity.

Floor 1393 is still 884.066 higher than the new peak. The [working prepared return](two-visits.md) lands there at +257.650. We have yet to reach that height with the needed motion and a fresh launch, or find a different way back to the waiting star.

## Reproduce

[Replay script](../instrumentation/fast-reset/uphill.py) · [selected stomach-slide observations](../instrumentation/fast-reset/uphill.csv) · [butt-slide controller inputs](../instrumentation/fast-reset/uphill_butt.csv). The [extended replay](../instrumentation/fast-reset/uphill_bend.py) uses the butt-slide sequence through 6407, then [these inputs](../instrumentation/fast-reset/uphill_bend.csv) and checks [this trace](../instrumentation/fast-reset/uphill_bend_trace.csv). The input files omit inherited A. The trace includes it. Run from the PSS project with the existing JP setup.

```powershell
$py = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B instrumentation/fast-reset/uphill.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/uphill_bend.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/bend_sticks.py ../../../build/pss-tyler/into1044/fast44.m64 --grid-only
& $py -B instrumentation/fast-reset/bend_sticks.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/bend_clearance.py ../../../build/pss-tyler/corner-study/surfaces
```

The selected audit passed the build, proof-hole, link, assumption and integration checks (187/187 modules at this revision).

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Uphill uphill_checked
```

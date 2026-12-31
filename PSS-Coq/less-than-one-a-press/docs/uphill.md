# Can Mario punch back up the slide?

**[Two ways to reach the same bend](rail-783.md)** now work with inherited A. One more walking update before the jump kick lets Mario climb on his stomach and tie the butt-slide peak. The two actions would leave the road differently, but neither takes off at wall 783. At the [earlier 770 → 784 crossing](seam-770.md) Mario needs extra height or a different action. The road stays beneath both slides across the seam.

**[How high can we get?](climb-height.md)** The [recorded climbs](climb-height.md#watch-both-controller-climbs) reach Y −3906.934 on the west wall and Y −3940.996 on the east. Both return to wall 784 below the charging rail. The ordinary two-stretch east approach has a conditional upper bound of −3939.062. Even reaching −3815 on the road would leave the earlier return-flight restrictions in force. A descending ledge grab would use a different test. Its height comparison passes near both climbs, but getting airborne there remains open.

**On the east side the butt slide gains 640.460 units and the stomach slide gains 641.703 from their respective landings.** Both end at the same height. The [repeated-attempt proof](climb-barrier.md) allows Mario to slide downhill before trying again. A single jump kick followed by repeated wall contacts carries him across the seam onto floor 1412 for one update. His star is still waiting when he rolls back. The controller routes use the established castle setup and Kieran’s opening. From the PSS entry onward they use only controller inputs, with A already held. Continuing to the top and collecting the star on a return visit remain open.

## Can we collect the star from here?

**[A rising freefall from the top stair](return-freefall.md)** now works with controller inputs after climbing to 1412. Release inherited A on 7077. A punch preserves +26 vertical speed as Mario steps off a corner, so he can rise and use Z. The nearest tested high freefall still misses by over 354 horizontal units beyond the disk. The ordinary punch cannot cover the distance even with a fresh heading each update under the proved movement bounds.

[We tried the return](two-visits.md#returning-from-the-wall-climb). Mario passes under the waiting star and can make another backward rollout after a new dive. On the best measured rollout his feet are 0.484 units from the center horizontally and 31 below the bottom of the exposed-star cuboid. He can also reach both 1585 rebound regions on the ground, including the exact western position. He lacks the fall that supplied the successful bounce.

## Crossing onto 1412

The trick is to change **which contact counts as a reflection**. On [the new run](../instrumentation/fast-reset/glance1067.csv), start the lighter stick (17, 66) on 6585, fourteen updates earlier than on the original run. Then use the [sixteen turning inputs](../instrumentation/fast-reset/glance1067.py) from 6683 through 6698. The facing advances by 512 each time, from +16099 to +24291, while the stored slide vector stays exactly the same. This preserves the climb along 783. The first hit on 1067 still comes on quarter four.

| Sample | Raw stick | Facing | Stored X, Z | What happened |
| --- | --- | --- | --- | --- |
| 6699 | +23, +78 | +24803 | +1.716, −3.613 | Reflect on 1067 |
| 6700 | +24, +97 | +25315 | +1.651, −2.400 | Four wall pushes, no reflection |
| 6701 | −126, −106 | +24803 | −1.138, −3.835 | Reflect again and restore speed four |
| 6702–6703 | −52, +127 then −65, +126 | +25315 then +25827 | −1.213, −1.664 by 6703 | Leave the wall |
| 6704 | −102, +126 | +25315 | −1.326, −0.606 | Touch floor 1412 |
| 6705 | Center | +24803 | −1.570, +0.837 | Return to 1409 |

The peak at **(−5875.861, −3940.996, −2620.158)** is 1.118 units farther uphill along Z and only **0.0703 higher** than the two-contact run. Mario gains height for 2,247 consecutive sliding updates. The box broke on 4245 and its own star is still waiting. The [older video](#the-earlier-two-contact-run-on-1409) shows the earlier ending. The local `build/pss-tyler/uphill-film/PSS-1412.mp4` shows this new one at 1/15 speed. From 34 through 6733 all 6,700 JP emulator samples matched the model on X, Y, Z, action, facing and signed speed. The wall, floor and stored velocities in the overlay come from the matching model.

### Why a third contact helps but a fourth doesn't on these inputs

The wall angle is −18872. Subtract Mario's facing and wrap to a signed 16-bit angle. At +24803 the difference is +21861, only 16 units past the end of the positive glancing range. At +25315 it is +21349, inside [10922, 21845]. The game still moves Mario out of the wall on 6700. It leaves the velocity alone after those pushes, so Mario can earn the next speed restoration a little farther up the road.

* The [first input scans](../instrumentation/fast-reset/first1067.csv) varied each of 6698 and 6699 separately on the original approach. Of 65,536 raw pairs at 6699, 30,472 ended with wall 1067. Their stored X components ranged from +1.715765 to +2.191576.
* The [joint grid](../instrumentation/fast-reset/glance_grid.py) combined 11 start times, eight amounts of preparatory turning and 7 × 7 × 6 requested directions on 6699–6701. After that it aimed at −13000 relative to the slide yaw through 6708. The [25,872 input sequences](../instrumentation/fast-reset/glance_grid.csv) produced 852 cases ending each of the first three updates on 1067, 261 with four and 145 with five. The fifth contact never decreased Z. No four-contact case reached 1412. All **41** crossings used sixteen turns, hit 1412 on 6704 with one of seven stored vectors and slipped back on 6705. This is a finite JP model search.
* [Changing buttons](../instrumentation/fast-reset/glance_controls.py) for one update at a time on 6683–6704 gave the same movement in all 154 comparisons using B, Z and C-up in any nonempty combination. From the recorded 6704 state, all 65,536 stick pairs with only A held sent Mario back to 1409. His resulting Z velocity ranged from +0.771515 to +0.905826.

**What Rocq establishes.** [Uphill.v](../proofs/Uphill.v) checks the JP and US normal and glancing test and the two signed angle differences. On 1412, gravity adds about +1.45917 to Z. For any incoming stored X in [−1.5, −1.2] and Z in [−0.7, 0], the ordinary slide calculation with a normalized stick gives **Z greater than +0.09** before another collision. The proof includes the recorded vector. The grid separately checks membership for all seven. Floor selection, wall pushes and controller reachability are separate from the theorem.

### How far does the obstruction extend?

The [interval calculation](../instrumentation/fast-reset/glance_interval.py) resolves velocity into the component uphill along 1067 and the component pointing into it. Start just before a speed-four first reflection from 1409 with stored X in [+0.07, +0.111] and Z in [−4, −3.998]. The inward component after reflection lies between +0.75 and +1.45 under the stated bounds. The recorded value is +0.813. A second reflection can occur one, two or three updates later while motion along the wall is still uphill. After it, the calculated minimum clearances beyond the 50-unit contact radius are respectively 0.0769, 0.1111 and 0.2557 before the uphill component expires. **No third reflection occurs during that continuous uphill motion in this model.** Glancing contacts before the second reflection are allowed.

This calculation assumes ordinary steering on 1409 or 1412, a speed-four restoration, at most 0.03 error in the reflected normal component, separation of at least 49.98 immediately after the second reflection, and no intervening translation or different wall. The script gives the slope, normalization, loss and rounding bounds. This is a conditional calculator result. It leaves open an approach from farther inside the road, a different velocity coming off 783, another action or a temporary downhill movement.

**What a better alignment would buy.** The [geometry calculator](../instrumentation/fast-reset/glance_tangent.cpp) kept the 6699 position but supplied facing +13896 and slide yaw +30280. The difference of −16384 keeps the facing unchanged in `update_sliding_angle`. This gives stored (+0.948094, −3.886016) instead of the observed (+1.715765, −3.613329). With partial stick magnitudes the calculator followed 1067 for 73 uphill updates, reaching floor 1420 at Y −3915.356. No tested angle and magnitude maintained this alignment on 1420. The search uses intended directions, prunes branches and supplies the initial motion. Neither its starting velocity nor its input sequence is controller-confirmed. To pursue this branch, first change how Mario leaves 783 so he reaches the new wall travelling closer to parallel.

## The earlier two-contact run on 1409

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

That climb lasts 2,246 uphill updates from the landing on 4457. Its peak is 47.469 higher than the first two recorded approaches. It was the best result in the earlier search, including 18,144 five-update continuations on the chosen approach. We have no proof that this is the highest point achievable.

**Why it stops.** Wall 1067 runs east by 137 for every 563 units uphill along Z. Wall 783 moves east by just 23 for every 832. The [stick check](../instrumentation/fast-reset/bend_sticks.py) tries all 65,536 raw stick pairs from each of two fixed states in the JP model, with A held and other buttons up. From the recorded 6699 state every pair keeps the final wall on 6700, but at best leaves +0.018408 stored X. From the recorded 6700 state **zero** pairs keep the final wall on 6701. Even the best X is −0.008760. These are [two separate scans](../instrumentation/fast-reset/bend_sticks.csv), so the second result applies to the recorded reflection, not every outcome of the first scan. Changing the facing earlier allows the glancing contact described above.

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

The [interval calculator](../instrumentation/fast-reset/bend_clearance.py) also screens the range covering **all** tested 6700 vectors from the fixed 6699 state, including the slightly positive ones. With the ordinary 1409 slide, loss in [0.95, 1.01], slope contributions in [−0.210, −0.207] and [1.10, 1.11], ground normal Y in [0.98, 1] and no intervening correction, it bounds the next X velocity above by +0.019621 while Z is at most −2.543. The minimum estimated distance to the 1066/1067 plane is 50.116 at the first quarter-step and 50.540 at the fourth, outside the 50-unit contact radius. Those are the only static wall candidates in the checked window. This wider exclusion is a conditional calculation, separate from the Rocq result.

Floor 1393 is still 883.996 higher than the 1412 peak. The [working prepared return](two-visits.md) lands there at +257.650. We have yet to reach that height with the needed motion and a fresh launch, or find a different way back to the waiting star.

## Reproduce

[Replay script](../instrumentation/fast-reset/uphill.py) · [selected stomach-slide observations](../instrumentation/fast-reset/uphill.csv) · [butt-slide controller inputs](../instrumentation/fast-reset/uphill_butt.csv). The [extended replay](../instrumentation/fast-reset/uphill_bend.py) uses the butt-slide sequence through 6407, then [these inputs](../instrumentation/fast-reset/uphill_bend.csv) and checks [this trace](../instrumentation/fast-reset/uphill_bend_trace.csv). The input files omit inherited A. The trace includes it. Run from the PSS project with the existing JP setup.

```powershell
$py = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B instrumentation/fast-reset/uphill.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/uphill_bend.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/bend_sticks.py ../../../build/pss-tyler/into1044/fast44.m64 --grid-only
& $py -B instrumentation/fast-reset/bend_sticks.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/bend_clearance.py ../../../build/pss-tyler/corner-study/surfaces
& $py -B instrumentation/fast-reset/first1067.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/glance1067.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/glance_controls.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/glance_grid.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/glance_interval.py
```

Run the conditional wall calculation from the same project under Ubuntu-24.04. Append `--trace` to the executable to print the chosen relative angles, magnitudes and positions.

```bash
g++ -std=c++17 -O2 -ffp-contract=off -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/glance_tangent.cpp -o build/glance_tangent
(cd ../../../build/pss-tyler/corner-study && \
  ../../../reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/build/glance_tangent)
```

The selected audit passed the build, proof-hole, link, assumption and integration checks (187/187 modules at this revision).

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Uphill uphill_checked
```

# Can floor 868 supply speed for nim’s T11?

**The speed exists in a prepared test. Controller access and a useful exit remain open.** The fastest measured departure is **+617.100464**. Another prepared run reaches **1510**, the floor of the [direct T11 setup](../docs/t11-routes.md#11-direct-ground-entry-on-1510), at **+107.998787** in hard knockback. These are separate runs. Neither gives a box-star pickup.

nim identified T11. Kieran made the reference recordings. These tests use the JP Wafel build with A released throughout PSS and with A held from before the warp. Each replay checks for a fresh A press. The common [entry script](../normal-entry/replay.py) prepares the castle window approach and lets the game warp Mario into the ordinary PSS idle spawn. The tunnel approaches, climbs and early launches use controller input alone throughout the slide. The charging and exit tests also supply an in-stage braking pose.

## Approaching from the tunnel

[access.py](access-868/access.py) takes the first 244 polls of [corner-inputs.csv](../normal-entry/corner-inputs.csv), then 28 polls at raw stick (−100, 0) and four at (0, −50), with no additional buttons.

| Zero-based poll | Controller result with either A history |
| --- | --- |
| 274 | Mario is 506.316285 units from the closest point of 868, its low corner at (−3930, 3523, 1674). |
| 275 | Butt slide on 1571 at +95.429268, position (−3934.321777, 3010.647217, 1724.461060). The truncated XZ coordinates lie inside 868. |

At (−3934, 1724) the game’s binary32 plane gives Y = 3543.927490 on 868. Mario is **533.280273 below**. To pass just the height test, the integer query Y would need to be at least 3466, another **455.353** units above his current height. That still leaves surface selection and action.

The optional JP survey evaluates the 39,362 integer XZ columns covered by 868. At (−3930, 1674) the smallest vertical gap to any lower static floor is **410.001953**, to rail 1088. The smallest gap to any of the seven surveyed road faces is **512.001953**, to road 819 under that rail. Considering only road that is the highest underlying face would give 517.810547. The survey checks projected triangles and their plane heights independently of the order of surface queries. Same-column height and three-dimensional distance to the nearest point answer different questions.

## Climbing beneath 868

**Mario can gain height without a new A press.** The [five JP replays](access-868/rise.py) start at the ordinary slide entrance with no in-stage placement. Each works both with A released and with A held through the warp. In every climbing segment below, each successive update ends higher than the previous one. Mario stays in butt slide with Y equal to the road height and vertical velocity zero. The ground step moves him up the slope. He gets no upward launch from these climbs.

| Replay | Completed input polls | Rise | Where the climb goes |
| --- | --- | ---: | --- |
| `climb` | 380–432 | 151.792480 | From 1580 at Y 2980.312256 to 1523 at Y 3132.104736. Mario passes beneath 868 at polls 393 and 394, then climbs away to the west. |
| `under` | 306–319 | 9.676025 | All 14 integer XZ samples lie under 868. Mario climbs from 1581 through 1571 to 820. The overhead face rises faster, from Y 3819.746 to 4136.387. |
| `return` | 305–318 | 3.789307 | Still underneath. The gap closes on each of the last eight updates, ending 533.280273 below 868. |
| `same` | 381–395 | 33.731445 | A different uphill approach ends at the original (−3934, 1724) column on 1571. The gap there is the same as before. |
| `narrow` | 276 | — | Changing the final four polls of the original approach to (60, −35) gives (−3934, 1725) on 1571, 532.302246 below 868. |

The large climb uses the first 272 polls of [braking-inputs.csv](braking-inputs.csv). Tap B with the stick centered at +131.335876. This **leaves braking** for butt slide. Steering uphill then spends speed, from +83.949 to +9.805 over the 52 rising updates. The climb entirely under 868 uses the first 247 polls of [corner-inputs.csv](../normal-entry/corner-inputs.csv) followed by five stick holds without extra buttons. The replay file gives all stick values and durations. No route ends an update on 868.

At the improved column Mario is at Y 3010.627441 and 868 is at Y 3542.929688. With the 78-unit allowance the integer query must be at least 3465. That is **454.372559 more height** just to pass this test at this column. Passing it would still leave floor selection and the braking action to resolve.

### What the height proof establishes

[Height868.v](../proofs/Height868.v) feeds [pss_speed_boundary](../proofs/MainTheorem.v) for JP and US.

* **Two exact increases.** At the four replay endpoint queries, Rocq checks triangle membership and executes the extracted Clight height assignment in `find_floor_from_list` with constructed local variables. The binary32 floor heights differ by exactly 621742/4096 and 39633/4096. The normal calculation uses the [project square-root convention](../proofs/GroundSource.v). Source checks also locate the origin calculation, the slide’s zero vertical velocity assignment and the ground step’s use of floor height for Y. The input histories, surface choices and intermediate states come from replay.
* **Room under 868.** Wherever the horizontal projection of 868 overlaps road faces 819, 820, 1519, 1523, 1571, 1580 or 1581, their exact plane heights lie between 3003.66 and 3017.35. This gives at most **13.69 units** of net gain between any two such road points, however often Mario turns around. The 151.792-unit climb leaves that region.
* **Required height.** Across all 1,126 static triangles, any point on another upward-facing triangle less than 530 horizontal units from a point on 868 lies at least **410** below that target point. Even allowing the target to be 80 above the query (78 plus two units of slack), the query must rise at least **330** above that support. From one of the seven road faces beneath 868, the bound is **425.65**, since the lowest point of 868 is at Y 3523. These are exact geometric implications. Applying them to game states requires the projected points and the stated height allowance. They do not bound every rounded collision result or rule out an airborne approach from farther away.

### Getting into braking

On 868, normal Y is about **0.05628225**. The ordinary walking branch of [begin_braking_action](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L501-L515) requires at least 0.17364818. Pressing C-up after reaching this floor in a walk cannot satisfy that comparison.

Turning around and crouch sliding have other branches into braking. Both check for sliding first. On dry slide terrain the [slipperiness test](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L573-L581) and [input update](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1340-L1343) normally set that input here. The [landing code](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1758-L1780) also checks steepness before first person. The earlier prepared freefall landing left 868 again on the next update. This source review leaves open transitions within the same update or cases where Mario’s height and the cached floor diverge.

[Height868.v](../proofs/Height868.v) checks the slide-terrain comparison in both generated versions. Among upward-facing PSS triangles with a vertex above Y 0, all pass that slippery test except 688, 689, 1797 and 1798, well away from the exit. The proof also steps through the generated turning-around and crouch-slide function bodies. Given the input field and memory layout hypotheses, if `INPUT_ABOVE_SLIDE` is set, every combination of the other bits, including C-up, reaches the earlier call for begin sliding or butt slide respectively. The execution stops at that call. Whether every reachable history sets the bit at the relevant instant remains open.

## Earlier airborne approaches

**A dive, a slide kick and a forward rollout all get airborne. Each tested flight ends on 853 before the first bend.** Continuing to the tunnel mouth puts Mario underneath 868. None of these approaches reaches it in braking.

The [controller verifier](access-868/air.py) counts completed polls from the ordinary JP PSS idle entry. Hold raw (0, 100) through the opening section and tap the listed buttons for one poll each. The file gives the exact continuation through both bends. All four trials work with A released and with A held through entry. The test checks every poll for a new A press and checks the resulting floor. A sampled floor means the support at the end of an update.

| Opening inputs | Maximum Y | Largest height above the road in flight | Landing poll on 853 | Speed on landing | Later speed under 868 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Z 91, B 92 | 6186 | 148.265 | 137 | +38.900 | +95.430 |
| B 91 | 6204 | 113.649 | 106 | +48.588 | +95.429 |
| B 68 and 79 | 6272 | 169.870 | 99 | +52.112 | +95.431 |
| B 77 and 88 | 6272 | **231.639** | 109 | +51.481 | **+99.623** |

The second B in each two-B opening comes during the dive slide on the flat. The rollout gains **128** above the entrance at Y 6144. Part of its 231.639 clearance comes from the road descending underneath. The longer rollout touches down at X +2000.036, Z −5631. It reaches the (−3934, 1725) column on 1571 after 274 polls, still 532.302 units below 868. The slide kick has a different advantage. It touches 853 at poll 112 and bounces with upward velocity +15, rising another **64** units before landing again.

### What the input searches covered

* **777 forward rollouts.** With A released, try a first B on polls 1–94, then a second B two to forty polls later during a dive slide on the flat while holding (0, 100). Among successful rollout starts, the fastest landing was +52.112362, while the farthest west was X +2000.036. Those are different timings.
* **4,964 braking exits.** With A released, tap B after 205–272 polls of [braking-inputs.csv](braking-inputs.csv). Use 72 stick directions at five-degree intervals and radius 100 rounded to raw input, plus neutral. Maintain that stick after B. Across 779,554 updates including the B polls, no airborne action or end-of-update support on 868 appeared. Stop on leaving butt slide, the exit position check (X > −3700 and Z ≥ 1000, tested every third update starting one after B), or 180 updates after B.
* **9,422 single-poll changes.** On each of the four routes after the final landing on 853 through the measured endpoint, try each nonempty combination of B, Z and C-up with the original stick at that poll. Across both A histories the slide flag stayed set, and that poll's action, position, support, facing, vertical velocity and forward speed matched the original. This compares immediate results. It does not test accumulated camera changes or multi-poll combinations.

### Clearance at the tunnel mouth

[Tunnel868.v](../proofs/Tunnel868.v) uses the actual JP and US triangles for ceilings 708 and 709. The exit segment runs from (−3930, 1674) to (−4057, 2698) in XZ. The generated [air-step code](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L388-L470) contains a 160-unit headroom check on the nonlanding path. The [floor query](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/engine/surface_collision.c#L401-L464) allows 78 units. The generated [braking branch](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1037-L1064) switches to freefall on a ground step that leaves the ground. Rocq checks those source patterns. A later landing would require a way back into braking.

Suppose Mario clears either ceiling with 160 units of headroom at a point within horizontal distance `D` of that segment. The ceiling there is at most `3523 + 0.18D` in exact geometry. Every point of 868 is at least Y 3523. For **any later** query at most 80 units below its target, the required net ascent from that cleared position is at least **80 − 0.18D**.

| Assumed maximum D | Minimum net ascent with two units of slack |
| ---: | ---: |
| 34 | 73.88 |
| 50 | 71 |
| 150 | 53 |

For a level or descending approach, D must be at least 444.444… units. A speed of 200 normally gives 50 units per quarter before pushes. D must include any pushes and coordinate differences in the comparison. This result requires a cleared position under 708 or 709 near the mouth. It leaves open a different way around the sides, a large displacement, a later source of upward motion and cases where that clearance premise fails. It does not impose the headroom test on a landing.

### What a later launch would have to change

Even if the **64-unit** slide-kick bounce could be repeated at the mouth, that much net rise alone falls seven short for D ≤ 50. A [ground pound startup](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L918-L940) could add at most 20 + 18 + … + 2 = **110** if all ten increments clear the ceiling. It also sets forward speed to zero. Using the nominal low corner Y 3523 and the 78-unit floor allowance, a setup relying on those increments alone would already need Y ≥ 3335 in a suitable column. Even the highest of the seven road planes under 868 is more than 317 units short of that starting height. This is a source calculation. Neither move has been activated at such a position. The next useful search would look for a way to arrive above the road on the open side of the mouth and still have a movement action that can gain height.

## Measuring the charge

The [original stock JP tests](README.md#controlled-comparison-on-face-868) supplied position, floor, floor height, yaw and +35 after establishing C-up braking. [charge.py](exit-868/charge.py) repeats the first 160 controller polls and the same kinds of placement closer to the two ends. It calculates Y from the JP plane at the truncated XZ query and checks the projected starting point. The controller is centered after placement.

| Prepared X, Z and yaw | Last full update on 868 | First freefall update | End of useful motion |
| --- | --- | --- | --- |
| −4054.15, 3263.5, 32176 | 118 at +612.208862 | 119 at **+617.100464** | Update 135 at Z = −8152.920410, Y = 3632.043457. Speed falls to −16 next update. |
| −3930.05, 1060.1, −576 | 116 at +602.425659 | 117 at **+607.317261** | Update 126 at Z = 8138.965332, Y = 3948.670898. Speed falls to −16 next update. |

The negative-Z departure gains three braking updates over the original +602.425659 test. While on the floor the tiny normal Y scales horizontal travel. In the air Mario covers hundreds of horizontal units each update and initially falls very little. On the fast negative-Z run he crosses Z = −5613 at Y = 3892, still over 6,000 units above the target road and far to its west.

## Getting back to ordinary floors

[landings.py](exit-868/landings.py) begins from the original prepared negative-Z pose (−4048.533333, 4107.389160, 3182.3), yaw 32176 and +35. Wait the listed number of braking updates, tap B once, center the stick for the indicated follow-up and count air updates starting **after** the transition to airborne butt slide.

| Braking updates and speed | Centered after B | Speed at transition | Result |
| --- | ---: | ---: | --- |
| 40 at +230.663940 | 5 | +102.436630 | Steer at facing minus 16384 yaw units. Bounce on 1079 on air update 24. Grounded butt slide on 1577 at +51.090660 with A up, or 1576 at +38.924564 with A held. |
| 88 at +465.460815 | 10 | +105.257996 | Aim at facing minus 6200 yaw units for one update, center for seven, then steer forward relative to facing. Freefall starts on air update 31. Land on **1510** at +107.998787 on update 90. |
| 91 at +480.135620 | 11 | +105.650002 | Steer forward relative to facing. Land on **1507** at +118.999977 on update 89. |

On 1510 Mario is at (1184.951294, −2347.401611, −5633.658203), yaw 26528. Hard backward ground knockback leaves **+32.958332** one update later. The demonstrated T11 pickup uses a different state on 1510 near (993, −2369, −5614), yaw −14480, in deceleration at +307.045898 before a +306.045898 launch. No universal minimum for every T11 setup follows from that example.

[neutral.py](exit-868/neutral.py) varies the supplied heading with no B press. Yaws 31696 and 31872 from the original negative-Z start return to 1088 and 1442 at +51.516 and +18.090. Yaws 1504 and 4096 from the positive-Z start return to 1580 and 1581 at +46.624 and +29.708. These low-speed landings explain why the previous 46,000 trials with speed cutoffs could miss ordinary returns.

## What Rocq proves

[Brake868.v](../proofs/Brake868.v) feeds [pss_speed_boundary](../proofs/MainTheorem.v). The collision data come from the generated JP and US initializers. The proof checks the six group headers and end markers and tests all 1,126 static triangles in each version. It uses face 868 at index 185, the other upward-facing triangles, and real points in their projected triangles, with heights from the same barycentric weights. It checks the binary32 normal calculation under the [existing square-root convention](../proofs/GroundSource.v), the failed normal comparison, and the presence of relevant comparisons and action targets in the generated code. Matching syntax does not prove execution of an action.

### Entry

* **Grounded transfer.** If 868 is at most 80 units above the point on a different static floor, horizontal displacement must be at least **1,911**. With a 102-unit height allowance, as for an exit from 868 without dropping farther, the distance is at least **1,820**. These budgets include pushes. They use the 78-unit floor-query allowance and 100-unit drop with two units of slack. Applying the result to a game step requires that the projected heights meet those bounds. Even a 155-unit horizontal quarter-step would need at least 1,756 additional units of displacement on entry.
* **Direct fall from another floor.** Let `n` be the number of full airborne updates before the last step. With initial vertical speed zero, descent is modeled as `2n(n−1)` through 19 updates and `75n−741` thereafter. Allow up to 80 units between query height and the higher floor. The straight-line distance required then exceeds **160(n+1) + 200**. The proof uses two lower bounds on descent, `40n−221` and `75n−741`, to check separating planes on whole triangles. Even granting one more full movement and 200 units of corrections, a run covering at most 160 horizontal units per update cannot make this direct approach. The same proof now gives the stronger bound **200(n+1) + 200** for a start on any other nonhorizontal, upward-facing static triangle. This includes the sloping tunnel road. The earlier 160 rate still applies to the flat entrance room. These rates are bounds on horizontal travel, including the stated correction budget. They are not speed caps imposed by the game.
* **A rollout with upward velocity.** [Tunnel868.v](../proofs/Tunnel868.v) also treats a direct flight from any other static upward-facing face. Give it up to 128 units of rise, the gain from upward speeds 30, 26, …, 2. After eight full updates, assume it has lost at least the ordinary descent for `n−8` updates from that generous peak. Include the same 80-unit query allowance. The necessary horizontal displacement then exceeds **60(n+1) + 200**. For at most 18 full updates the geometry alone rules out the required transfer within 1,340 units. Starting at 19 updates, the descent has caught up enough to reuse the from-rest bound with `n−12` updates. The proof assumes a height envelope and displacement limit. It does not derive these from every possible action, and a renewed bounce, interrupted fall or different gravity can change the result.

### Straight charge from +35

Suppose each full supported update adds 4.89 to 4.89161 to forward speed, and travel projected along a fixed unit direction increases by at least `0.0562 × new speed − 0.01`. Allow three units of discrepancy between total travel and the projected endpoint displacement, and at most 4.89161 more speed on departure. The face fits inside a 127 by 2,253 rectangle with diagonal below 2,257. By update 121 the required travel would exceed 2,265. Therefore at most **120 full braking updates** fit, and the exit speed is at most **+626.88481**. The two prepared replays check the speed and progress inequalities numerically. The +617.100464 run gets 118 full updates. The ceiling need not be attainable. It does not cover a higher starting speed, reversing course, or other ways of charging.

### Direct flight to 1510

The faces differ in height by at least **5,803**. Allow two units of vertical slack, at most 75 descent per update, and at most 684 in the first 19 updates. Even counting the final partial update, at least **87 full air updates** precede landing. If the first 30 permit steering and the rest are ordinary fixed-facing freefall, at least **57** full updates remain. The [airborne butt slide transition](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L1435-L1446) requires the floor to be more than 500 below Mario after the timer passes 30. A nearby surface can delay it.

For the last 57 full updates, use a common horizontal axis of length at most one. Assume projected travel per update is at least the corresponding speed minus one. Whenever the later speed is at least 100, it can exceed the preceding speed by at most 0.16, including the landing update. This allows sideways steering in [ordinary freefall](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L216-L250). The proof uses these inequalities as hypotheses. The JP run to 1510 satisfies the numerical checks with 59 full freefall updates and 5,909.437 projected units over the last 57.

| Additional assumption | Consequence |
| --- | --- |
| The last 57 full updates cover at most the total projected separation of 868 and 1510 plus 300 units. | Arrival speed is **below +197**. The separation is at most 10,600. Reaching +197 would require 10,907.52 projected units. |
| Start the last 57 full updates anywhere in the ±8,192 map square. Grant 200 units of extra travel over the projection from there to 1510. No assumption on the earlier path is needed. | Arrival speed is **below +306**. The maximum budget is 16,914 + 200. Reaching +306 would require 17,120.52 projected units. |

These results bound arrival before further acceleration. They leave open an intermediate landing, a speed-preserving redirection, a delayed action change, lower-speed T11 setups and other paths to the star. The uphill routes show that gaining road height alone leaves too large a gap. The earlier launches land on 853. A more useful test is whether Mario can acquire an upward impulse near or beyond the mouth, where it could still help at the low corner. A route also needs a means of entering braking. Additional straight braking time alone cannot fix either end of the route.

## Gameplay recordings

Six A-released replays on the JP ROM in Mupen64Plus matched the Wafel traces for action, forward speed, position, floor height and facing at every compared update. The emulator used level select for the ordinary PSS spawn. The controller-only approach starts its recorded inputs after 41 neutral updates. Its comparison covers inputs from that point through the follow-through. The five prepared comparisons start at stage update 41 and include the supplied braking pose at update 160. All six include 60 neutral updates after the original checks.

The local recordings in `build/pss-tyler/gameplay-868/videos/` start at the PSS entrance and retain consecutive game frames at 30 fps, the original camera and stereo game sound. Clip 01 reaches the road beneath 868. Clips 02 and 06 show the +617 and +607 departures. Clips 03, 04 and 05 land on 1510, 1577 and 1507 respectively. The visible change of position about 5.3 seconds into clips 02–06 is the prepared placement. None shows a controller route onto 868 or a star pickup.

Two additional A-released recordings in `build/pss-tyler/films-height868/videos/` show the new climbs with continuous gameplay and stereo game audio. Both start from JP level select without any in-stage placement. In `01-pss-868-climb.mp4` the initial drop differs from the Wafel idle start. The compared state fields match for all 440 ticks from 28 through 467, including the entire climb. In `02-pss-868-under.mp4` all 355 states match after 41 entrance polls. Both include 35 neutral polls after the measured segment. Use the optional `--export` directory argument to `rise.py` for these two Wafel input sequences and traces.

The two earlier launches are recorded locally in `build/pss-tyler/latebounce/videos/`. The A-released JP level-select replays use the ordinary spawn and no in-stage placement. In `pss-868-slide-kick.mp4` all 339 compared states match Wafel from emulator ticks 41–379. In `pss-868-high-rollout.mp4` all 310 match over ticks 41–350. The comparisons include 35 neutral follow-up polls in each case. Both videos retain continuous gameplay and stereo game audio.

## Reproduction

Use the [project guide](../docs/guide.md) for the Rocq pipeline and Wafel runtime. From the workspace root in PowerShell, the six verifiers use the local JP build. The quick flight check is `air.py` alone. Add `--branches` for single-poll variations and `--sweep` for the rollout and braking sweeps. The optional `--survey` consumes the [existing surface dump](../instrumentation/late-1042/search/README.md#local-inputs). Omit that option and its argument for the controller-only check alone.

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$brake = "$fork/PSS-Coq/less-than-one-a-press/braking-speed"
& $python -B "$brake/access-868/access.py" --survey build/pss-tyler/corner-study/surfaces
& $python -B "$brake/access-868/rise.py"
& $python -B "$brake/access-868/air.py" --branches --sweep
& $python -B "$brake/exit-868/charge.py"
& $python -B "$brake/exit-868/neutral.py"
& $python -B "$brake/exit-868/landings.py"
```

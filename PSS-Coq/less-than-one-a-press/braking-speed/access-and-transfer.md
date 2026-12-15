# Can floor 868 supply speed for nim’s T11?

**The speed exists in a prepared test. Controller access and a useful exit remain open.** The fastest measured departure is **+617.100464**. Another prepared run reaches **1510**, the floor of the [direct T11 setup](../docs/t11-routes.md#11-direct-ground-entry-on-1510), at **+107.998787** in hard knockback. These are separate runs. Neither gives a box-star pickup.

nim identified T11. Kieran made the reference recordings. These tests use the JP Wafel build with A released throughout PSS and with A held from before the warp. Each replay checks for a fresh A press. The common [entry script](../normal-entry/replay.py) prepares the castle window approach and lets the game warp Mario into the ordinary PSS idle spawn. Only the approach below uses controller input alone throughout the slide. The charging and exit tests also supply an in-stage braking pose.

## Approaching from the tunnel

[access.py](access-868/access.py) takes the first 244 polls of [corner-inputs.csv](../normal-entry/corner-inputs.csv), then 28 polls at raw stick (−100, 0) and four at (0, −50), with no additional buttons.

| Zero-based poll | Controller result with either A history |
| --- | --- |
| 274 | Mario is 506.316285 units from the closest point of 868, its low corner at (−3930, 3523, 1674). |
| 275 | Butt slide on 1571 at +95.429268, position (−3934.321777, 3010.647217, 1724.461060). The truncated XZ coordinates lie inside 868. |

At (−3934, 1724) the game’s binary32 plane gives Y = 3543.927490 on 868. Mario is **533.280273 below**. To pass just the height test, the integer query Y would need to be at least 3466, another **455.353** units above his current height. That still leaves surface selection and action.

The optional JP survey evaluates the 39,362 integer XZ columns covered by 868. At (−3930, 1674) the smallest vertical gap to any lower static floor is **410.001953**, to rail 1088. The smallest gap to any of the seven surveyed road faces is **512.001953**, to road 819 under that rail. Considering only road that is the highest underlying face would give 517.810547. The survey checks projected triangles and their plane heights independently of the order of surface queries. Same-column height and three-dimensional distance to the nearest point answer different questions.

### Getting into braking

On 868, normal Y is about **0.05628225**. The ordinary walking branch of [begin_braking_action](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L501-L515) requires at least 0.17364818. Pressing C-up after reaching this floor in a walk cannot satisfy that comparison.

Turning around and crouch sliding have other branches into braking. Both check for sliding first. On dry slide terrain the [slipperiness test](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L573-L581) and [input update](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1340-L1343) normally set that input here. The [landing code](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1758-L1780) also checks steepness before first person. The earlier prepared freefall landing left 868 again on the next update. This source review leaves open transitions within the same update or cases where Mario’s height and the cached floor diverge.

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
* **Direct fall from another floor.** Let `n` be the number of full airborne updates before the last step. With initial vertical speed zero, descent is modeled as `2n(n−1)` through 19 updates and `75n−741` thereafter. Allow up to 80 units between query height and the higher floor. The straight-line distance required then exceeds **160(n+1) + 200**. The proof uses two lower bounds on descent, `40n−221` and `75n−741`, to check separating planes on whole triangles. Even granting one more full movement and 200 units of corrections, a run covering at most 160 horizontal units per update cannot make this direct approach. The recorded +131.335876 tunnel run is below this rate. A faster approach, initial upward velocity, bounce, dynamic support or altered fall can change the calculation.

### Straight charge from +35

Suppose each full supported update adds 4.89 to 4.89161 to forward speed, and travel projected along a fixed unit direction increases by at least `0.0562 × new speed − 0.01`. Allow three units of discrepancy between total travel and the projected endpoint displacement, and at most 4.89161 more speed on departure. The face fits inside a 127 by 2,253 rectangle with diagonal below 2,257. By update 121 the required travel would exceed 2,265. Therefore at most **120 full braking updates** fit, and the exit speed is at most **+626.88481**. The two prepared replays check the speed and progress inequalities numerically. The +617.100464 run gets 118 full updates. The ceiling need not be attainable. It does not cover a higher starting speed, reversing course, or other ways of charging.

### Direct flight to 1510

The faces differ in height by at least **5,803**. Allow two units of vertical slack, at most 75 descent per update, and at most 684 in the first 19 updates. Even counting the final partial update, at least **87 full air updates** precede landing. If the first 30 permit steering and the rest are ordinary fixed-facing freefall, at least **57** full updates remain. The [airborne butt slide transition](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L1435-L1446) requires the floor to be more than 500 below Mario after the timer passes 30. A nearby surface can delay it.

For the last 57 full updates, use a common horizontal axis of length at most one. Assume projected travel per update is at least the corresponding speed minus one. Whenever the later speed is at least 100, it can exceed the preceding speed by at most 0.16, including the landing update. This allows sideways steering in [ordinary freefall](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L216-L250). The proof uses these inequalities as hypotheses. The JP run to 1510 satisfies the numerical checks with 59 full freefall updates and 5,909.437 projected units over the last 57.

| Additional assumption | Consequence |
| --- | --- |
| The last 57 full updates cover at most the total projected separation of 868 and 1510 plus 300 units. | Arrival speed is **below +197**. The separation is at most 10,600. Reaching +197 would require 10,907.52 projected units. |
| Start the last 57 full updates anywhere in the ±8,192 map square. Grant 200 units of extra travel over the projection from there to 1510. No assumption on the earlier path is needed. | Arrival speed is **below +306**. The maximum budget is 16,914 + 200. Reaching +306 would require 17,120.52 projected units. |

These results bound arrival before further acceleration. They leave open an intermediate landing, a speed-preserving redirection, a delayed action change, lower-speed T11 setups and other paths to the star. For a further 868 attempt the most useful new evidence would be a controller input sequence that gains height or interrupts the fall near the tunnel exit. Additional straight braking time alone cannot fix either end of the route.

## Gameplay recordings

Six A-released replays on the JP ROM in Mupen64Plus matched the Wafel traces for action, forward speed, position, floor height and facing at every compared update. The emulator used level select for the ordinary PSS spawn. The controller-only approach starts its recorded inputs after 41 neutral updates. Its comparison covers inputs from that point through the follow-through. The five prepared comparisons start at stage update 41 and include the supplied braking pose at update 160. All six include 60 neutral updates after the original checks.

The local recordings in `build/pss-tyler/gameplay-868/videos/` start at the PSS entrance and retain consecutive game frames at 30 fps, the original camera and stereo game sound. Clip 01 reaches the road beneath 868. Clips 02 and 06 show the +617 and +607 departures. Clips 03, 04 and 05 land on 1510, 1577 and 1507 respectively. The visible change of position about 5.3 seconds into clips 02–06 is the prepared placement. None shows a controller route onto 868 or a star pickup.

## Reproduction

Use the [project guide](../docs/guide.md) for the Rocq pipeline and Wafel runtime. From the workspace root in PowerShell, the four verifiers use the local JP build. The optional `--survey` consumes the [existing surface dump](../instrumentation/late-1042/search/README.md#local-inputs). Omit that option and its argument for the controller-only check alone.

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$brake = "$fork/PSS-Coq/less-than-one-a-press/braking-speed"
& $python -B "$brake/access-868/access.py" --survey build/pss-tyler/corner-study/surfaces
& $python -B "$brake/exit-868/charge.py"
& $python -B "$brake/exit-868/neutral.py"
& $python -B "$brake/exit-868/landings.py"
```

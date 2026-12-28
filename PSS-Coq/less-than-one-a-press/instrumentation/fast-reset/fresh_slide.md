# Can Mario save the first grounded butt slide for nim’s T11?

**The first slide can launch Mario right back into the air. We reproduced it on floor 984. We still lack the speed, facing and position together near 1510.** All new JP trials keep inherited A through PSS, follow Kieran’s opening after the castle setup, and branch by controller input alone. The earlier [prepared pickup](ground1510.md) starts its first grounded movement at +307.640472 near X 993.000122 and Z −5614.000488. That speed is a useful comparison point. The global minimum remains unknown.

## Why clearing the camera on 1510 would be too late

The game checks facing when choosing between butt and stomach slides. In `src/game/mario.c`, `ACT_BEGIN_SLIDING` calls `mario_facing_downhill(m, FALSE)`. A negative speed does not reverse the facing for this test. The wrapped difference between floor angle and facing must be strictly between −16384 and +16384. At floor angle −24864, the signed facing intervals are −32768 through −8481 and +24289 through +32767.

In the [two JP crossings](fresh_charge_jp.py), first-person input still blocks the automatic slide. The table asks which action the normal slide selector would pick **if** it ran on the next poll, keeping the current facing. We read the next poll’s floor angle since the game updates geometry before acting.

| Plan | Completed sample | Floor | Speed | Facing | Stored X, Z velocity | Selection |
|---|---:|---:|---:|---:|---|---|
| 6828 | 3676 | 1511 | −314.284 | +31702 | −32.244, +312.625 | Butt |
| 6828 | 3677 | 1510 | +313.284 | +15626 | +312.435, +23.047 | Stomach |
| 44 | 3676 | 1511 | −312.465 | +31702 | −32.058, +310.816 | Butt |
| 44 | 3677 | 1510 | +311.465 | +15626 | +310.621, +22.913 | Stomach |

One update earlier the slide type works, but Mario moves almost entirely along positive Z. The pickup starts with strong negative X movement. A controller change that also changes the incoming trajectory is still worth considering. Merely clearing the first-person restriction at either of these positions would leave a substantial problem.

### How often does the facing work?

The [calculator](rear_incoming.cpp) followed 402,571 archived prefix rows under the existing ground deceleration model to the first unsupported step, loss of speed or sample 3750. The [extra check](fresh_gate.h) takes completed movements at speed magnitude at least 300 in X 300 to 2400 and Z −6600 to −4900. It applies the next two pre-action wall queries and checks the resulting floor. Each visit counts separately, including shared prefixes. We grant automatic slide selection for this question. The counts do not imply that any controller can clear the camera flag at that moment.

| Floor | Visits | Of those, at least 306 | Butt facing at 300 or more | Of those, positive speed | Strongest westward X at butt facing |
|---|---:|---:|---:|---:|---:|
| 1507 | 67,705 | 43,316 | 59,999 | 5,893 | −158.325 |
| 1508 | 57,734 | 46,883 | 44,498 | 0 | −117.662 |
| 1509 | 71,864 | 62,445 | 2,360 | 0 | −84.203 |
| 1510 | 8,503 | 3,453 | 0 | 0 | — |
| 1511 | 22,061 | 13,127 | 18,887 | 0 | −32.347 |

This last column uses signed forward speed and facing before the next slide update. Wall pushes during the next movement can change the result. The most promising place in this screen to test a different transition is 1507. It alone gave positive speed with a suitable facing. Plan 5087 in `bend-inputs/starts` at 3689 is the strongest westward example at +300.314. Even that example starts well east of the desired launch. The [separate local charge test](fresh_charge.md) found no aligned stationary braking hold on 1510.

## What happens after a freefall landing?

The [static search](fresh_fall.cpp) kept 160,810 distinct drops at Y ≥ −2450, entering the drop update at speed magnitude ≥ 265. For the first three airborne movements and the remaining flight we independently tried neutral and eight full-stick directions, skipping redundant second choices for short flights. Of 13,023,490 modeled flights, 1,721 landed on a counted surface. The highest landing was Y −3757.021. None landed on 1507–1511 or moved onto them during the pre-action wall checks. This simplified flight model omits other action changes, ledges and ceiling behavior.

The [JP check](fresh_fall.py) took 21 controller histories through 81 flight schedules each. There were 109 freefall landings across 983, 984, 1404, 1405, 1406 and 1408. We tried 54 next inputs per landing, including B, Z and C-up combinations. All 5,886 ran the grounded butt-slide action on that first update. The game corrected the position before dispatch in 216 cases. In 648 cases Mario was airborne again by the end of the same update. Reading only the final action would miss those first slides.

* The fastest slide ended at +278.474 on 1408.
* The fastest immediate relaunch ended at +232.884 from 984 over 1420.
* A simple example is plan 7380 with relative angles 32768 then 49152. Mario landed on 984 at +228.467 on sample 3743. Neutral on 3744 produced airborne butt slide at +225.541. All tested first slides began at X ≤ 0.

## Braking can restore the movement vector

The [braking tests](fresh_brake.py) tried 22,176 C-up schedules from seven floor 982 histories with and without Z. Of 779 fast braking entries, 712 remained after grouping by observed pose, input and camera fields. All retained cases used Z. They spent a crouch-slide update earlier, so this is a different mechanism from saving the first grounded slide. Continuing with neutral until a single centered B press gave 2,061 trials at speed magnitude ≥ 300. In 1,236 the game executed butt slide and still had at least 300 speed after movement. None relaunched immediately or began on 1507–1511.

The closest of these starts was still 6,080.689 horizontal units from the target. Use plan 13 through 3625, Z and C-up with stick (92, −75) on 3626, then center until B on 3657. Mario leaves 1424 at −319.735 and finishes the slide update on 1429 at −311.003.

The fast44 replay shows why the earlier slide does not always end the experiment. The crouch slide caps the stored velocity. Braking reconstructs the vector from forward speed, so a later B press can spend another high-speed movement.

| Sample | Extra input | Action sequence | End speed | Stored horizontal magnitude |
|---|---|---|---:|---:|
| 3626 | Z and C-up (−35, −104) | Walk to crouch slide | −356.704 | 100 |
| 3627 | Neutral | Crouch slide to braking | −355.304 | 355.304 |
| 3628 | B (−120, 0) | Braking to moving punch to butt slide | −347.204 | 100 |
| 3629 | Neutral | Butt slide | −97.255 | 97.255 |

A useful follow-up would have to produce braking much later or change where the freefall lands. These are finite searches and controller observations. They establish neither a general exclusion nor a controller-only box-star pickup.

## Reproduction

From the workspace with the existing JP runtime and input banks, run in PowerShell.

~~~powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$m = 'build/pss-tyler/into1044/fast44.m64'
& $jp -B "$f/fresh_charge_jp.py" $m
& $jp -B "$f/fresh_fall.py" $m
& $jp -B "$f/fresh_brake.py" $m
~~~

From the same workspace in Ubuntu-24.04 with the existing calculator geometry and archives, run the following.

~~~bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
f=$p/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$f/rear_incoming.cpp" -o "$p/build/fresh_gate"
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$f/fresh_fall.cpp" -o "$p/build/fresh_fall"
cd build/pss-tyler/corner-study
"../../../$p/build/fresh_gate" --first-slide
OMP_NUM_THREADS=2 "../../../$p/build/fresh_fall" 8
~~~

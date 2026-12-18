# Can the fast sidestep keep speed and aim at −5673?

**The fast line keeps −372.727142 at 3618, but it resets to yaw zero.** The [earlier west walk](alt5673.md) reaches −5673 and matches all eight outgoing yaws at a cost of speed and time. Neither line gives a continuous controller pickup. Use the [calculator](../../docs/wall-orders.md) to compare the two controller traces.

nim identified T11. Kieran made the opening recording. These [JP tests](reset5673.py) use the ordinary PSS window warp after the prepared castle approach and the floor 982 charge. Both A histories avoid a new A press in PSS.

## Changing the final airborne input

Take [fast row 13292](fast1001.md) through 3602, including (5, −122) on 3601 and (−51, −121) on 3602. Use the indicated stick on 3603. Keep the three fast44 landing inputs, C-up with (−112, −124) on 3607 and (0, −120) on 3608. Center thereafter.

| Stick on 3603 | X on 3607 | X on 3618 | Z on 3618 | Speed on 3618 |
| --- | ---: | ---: | ---: | ---: |
| (−100, −14), original | −5939.245117 | −5923 | 2339.447754 | −371.642700 |
| (−117, −14), closest X | −5939.365723 | −5923 | 2339.641113 | −371.625000 |
| (−30, −128), fastest reset | −5903.362305 | −5903.362305 | 2327.543701 | **−372.727142** |

The second stick gets within 0.00390625 of the earlier target X at the sidestep. That precision is lost on 3609 when 1648 pushes three times and 1647 pushes once. The third stick avoids those pushes. For all three, the walk against 735 on 3607 stores action state 1 and argument 0. Braking restores that stored angle. Yaw stays zero from 3608 through 3636, and Mario turns on 1135 at 3637. Movement, actions, pushes and first-person bits agree in the inherited-A and A-up replays.

## Controller searches

* With inherited A, vary **all 65,536 raw stick pairs on 3603** while keeping every other input fixed. Every case stores the same sidestep argument and starts decelerating at yaw zero. The last two rows above minimize the X error and maximize the speed magnitude at the reset, respectively.
* Separately vary **all 65,536 pairs on 3607** on the original line, still using C-up. The 65,311 moving inputs produce 372 walking yaws, all replaced by zero on 3608. The remaining 225 inputs are in the stick dead zone and do not start that walk.
* On the original line choose a single C-up tap or none on 3603…3607. Independently choose a single B, Z or B+Z tap or none on the same interval. For each of 3604…3606 choose the original landing stick or (−112, −124), then use center or (0, −120) on 3608. Of **1,536 schedules per A history**, ten per history reach speed ≤ −368.75 and Z ≤ 3000 on 3618. They all keep the original landing sticks, C-up on 3607 and motion on 3608. All ten decelerate at yaw zero.

These are separate sweeps. They leave simultaneous changes to several sticks and earlier charging cycles open.

## What one freely chosen heading can do

The [static ground model](reset5673.cpp) starts at the measured 3608 states and checks the computed 3618 positions, floor and speeds against the replays. After each modeled update starting at 3608, substitute every signed 16-bit yaw once, retaining position, action and speed. Follow continued deceleration until the first unsupported movement or drop, or until the magnitude is at most 300. The substitution is a diagnostic and has no demonstrated controller input.

| Line | Last substitution sample | Trials | Modeled movements |
| --- | ---: | ---: | ---: |
| Original | 3689 | 5,373,952 | 163,459,800 |
| Closest X | 3689 | 5,373,952 | 163,462,158 |
| Fastest reset | 3687 | 5,242,880 | 165,938,816 |

**None of 15,990,784 trials** gives consecutive upper pushes 903 → 1034 or 1038 in one quarter. This explains why the [second correction after 1191](late7328.md) matters on these starts. The scan omits air control, other actions, other starting states and later recoveries. It is separate from the proof.

## What Rocq rules out

[Aim1001](../../proofs/Aim1001.v) checks the relevant storage, restoration and walking-rate patterns in the JP and US generated code. Its theorems apply to the stated angular changes. The replays establish which branches these particular inputs take.

* From −32768, changes bounded by 2048 per walk need at least **14** updates to enter −5824…−5504, even allowing angle wrap. Only twelve updates fit from 3607 through 3618. A walking-only solution with that initial facing must begin by 3605.
* The 54 wall triangles whose bounding boxes intersect X −7800…−5000, Y −4800…−4000, Z ≥ −1000 all have normal yaws divisible by 8192. After the reset to zero, any number of ordinary sign-changing reflections on those normals and intervening coasts keeps yaw divisible by 16384. Neither sign supplies the requested direction.
* From the working eight-turn output −28809 at negative speed, no sequence of up to two ordinary turns using any PSS wall reaches the −7328…−7313 direction bin. The comparison accounts for the speed sign after each turn. Among the 60 wall boxes intersecting X 0…3300, Y −2750…−1700, Z −7500…−4300 even three turns fail. Restricting these to walls with maximum vertex X ≥ 682 excludes four as well.
* Without that last restriction, the normal yaws 10909, 16984, 21965, −6135 give −7323 in the angular calculation. This supplies no contact positions or timing. The [JP example](late7328.md) achieving exactly −7328 starts 1191 from a different approach and finishes far west of the needed position.

A promising next test is to replace the 1198 approach to 1191, seeking a positive departure that reaches the vicinity of X 1852, Z −5646 with the correct travel direction. The existing 1198 turn cannot feed the demonstrated 1037 repeat in the needed sector. Monitor the position and speed at the final change as well as its yaw.

## Reproduction

Use the [guide variables](../../docs/guide.md) in PowerShell. Omit the sweep option for the three replays and button schedules alone.

```powershell
& $python -B "$pss/instrumentation/fast-reset/reset5673.py" $movie --sweep 3607 3603
```

In Ubuntu-24.04 from the workspace root, with the [local JP surface data](../late-1042/search/README.md), run

```bash
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/aim5673
g++ -O3 -ffp-contract=off -std=c++17 -fopenmp -Ireference-sm64-decomp/include "$f/reset5673.cpp" -o build/pss-tyler/aim5673/reset5673
(cd build/pss-tyler/corner-study && OMP_NUM_THREADS=2 ../aim5673/reset5673)
```

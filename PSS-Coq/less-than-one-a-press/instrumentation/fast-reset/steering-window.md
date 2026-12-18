# Steering before 1135 and after 1191

**One real steering update is available near the early position. A useful turn on 1512 remains open.** The [braking approach](regain3629.md) starts steering just 0.013794 horizontal units from the 3629 point, 16 updates late. It misses the heading and the next movement loses speed. On the return, a [shorter prepared pickup](short1191.md) now skips the need to turn on 1512 by changing direction one update earlier on 1508. That change is still supplied. The [1062 and 997 replays](detour1062.md) get closer or arrive sooner at different walls. Neither reaches T11.

nim identified T11. Kieran developed the reference recordings. These JP Wafel checks use a prepared castle approach, the window warp, ordinary PSS entry and the floor 982 charge. No branch makes a fresh A press. Controller cases have no in-stage edits. The experiments with supplied changes below measure what would be useful if a suitable predecessor could be reached. The ground searches are finite models separate from JP. None is a Rocq proof or a continuous controller pickup.

## What the controller can do

* **Near 3629.** Enter braking via Z + C-up on 3627 after the changed west walk. At 3645 Mario is at X −5895, Z −1575.125122 on floor 1410 with speed −339.141632 and facing −4471. While braking he can use B even with both camera bits active. B and opposite sticks change his facing to −4966 or −4034 on 3646. All 6,150 tested slide branches across three approaches stayed grounded with at most 97.245 speed magnitude after the following centered update. Continuing to brake instead keeps −337.255 through 3647, facing −4471.
* **On the unchanged fast line.** Row 5057 actually reaches X −5895, Z −1575.138916 at −361.780701 on 3629. It is already decelerating, with yaw zero. Getting even closer on the braking branch would leave the action, speed and heading differences intact.
* **After a real 1191 turn.** Two controller lines cross 1512 with **positive** speed. These cross the same triangle at different positions and times from row 5057. The earlier [997 line](walk1205.md) crosses it on 3703 at −283.837341.

| JP controller case | Turn on 1191 | First subsequent 1512 point | X, Z on 1512 | Speed, facing |
| --- | --- | --- | --- | --- |
| side with two changed walks | 3688, +300.698547 | 3692 | 1535.476, −5126.362 | +296.698547, −6 |
| fast44, C-up (−8, −11) at 3626 | 3689, +299.883850 | 3693 | 1741.154, −5210.475 | +295.883850, +2510 |

On the next poll from each 1512 point the [JP checks](steering-window.py) try every subset of B, Z, L, R and four C buttons with each axis at −120, 0 or +120. Both A histories match centered movement on all 9,216 branches, counting 2,304 per point and history. On the second line Mario reaches freefall at +285.883850 on 3703 at X 2292.496, Z −2547.913. On 3704 the flags clear and opposite X sticks produce X velocities +76.700 and +58.182. Both Z velocities exceed +273. The change comes ten movements after first reaching 1512 plus one poll to steer, far from the needed return.

**Pause and camera check.** Compare three active updates starting with 3629 on 5057, 3674 on 5057 with the earlier +1130 supplied, and 3703 on the controller 997 route. For each window, vary pause, R and C-up on entry and resumption, B/Z and five stick directions, with A up from entry, continuously held, or released once at either of two times. All 7,680 schedules matched centered movement on the active updates. The paused camera mask includes 0x8000 and 0x2000. Resuming removes the pause bit while preserving the request. The comparison checks action, XYZ, velocity, speed, facing, floor, wall, pushes and both first-person bits. It does not compare every byte of game state.

## Would clearing the request help?

In [act_decelerating](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1114) first-person input closes the normal action choices. When it is absent, [should_begin_sliding](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L467-L478) runs before the walking and punch tests. On these slopes, Mario starts sliding. The [slide calculation](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L159-L218) uses the fast velocity once and stores a vector limited to magnitude 100.

**Diagnostic only.** Clear just 0x2000 after each listed sample, try all 65,536 raw sticks with inherited A and no other buttons, then center once. The late 5057 cases also supply +1130 after 3629. The short one includes the changed precursor. All 327,680 branches enter butt slide and stay in it on the centered poll. No early trial gives +1129 or +1130 and no late trial gives −7408…−7394.

| State before stick | Observed facing extrema | Most negative X velocity or smallest Z velocity | Largest speed magnitude after centering |
| --- | --- | ---: | ---: |
| 3628, floor 1410 | −512 to +512 | X −17.802 | 97.079 |
| 3629, floor 1410 | −512 to +512 | X −17.753 | 96.986 |
| 3673, floor 1506 | −32556 to −31581 | Z +304.117 | 97.226 |
| 3674, floor 1512 | −32556 to −31551 | Z +302.539 | 97.226 |
| Short return 3673, floor 1508 | −32556 to −31551 | Z +301.671 | 97.226 |

For comparison, the prepared +1130 movement needs about −38.7 X velocity. The −7408 return on 1512 needs about +205.9 X and **−239.4 Z**. The maximum X velocity after clearing the request there is +35.983. Every tested stick still goes toward increasing Z. An action that merely clears the camera request at the target leaves both a direction problem and a speed problem.

## Can the road make the turn?

The [ground screen](floor1512.cpp) reads the 34 existing start tables used by [to997](to997.md). It looks for the first crossing of 1512 within eight movements after a turn on 1191 or 1192. It runs through at most 115 updates per row while entering each step above 240 speed magnitude. It stops on a drop or unsupported movement, or on the first further turn after crossing. The 343,328 rows may overlap across tables and are not 343,328 independently verified full trajectories.

* 16,006 rows cross, 13,088 after 1191 and 2,918 after 1192. None turns on the very next movement. Of 7,435 modeled drops before the next turn, the first come ten movements after crossing. The two JP controller replays above reproduce the highest observed crossing speed and one of those first drops.
* A separate prepared grid uses X 600…1700, Z −6900…−5600 at +320.780701, querying the road from Y −2100 and keeping floors 1450…1550. Require an immediate turn on 1191/1192 and a crossing of 1512 within five movements. At +19774 and position step 4, 8,413 of 15,388 turns cross. At every 64th facing and position step 20, 27,852 of 216,682 turns cross. In both tests no crossing turns on the next movement. The only first subsequent turns through movement 12 after 1191/1192 are 1187 and 1188. The wider heading test yields 397 drops.
* One such **prepared** JP example starts after 3670 at X 1380, Z −6080 on 1502 at +320.780701, yaw +22208. Mario turns on 1191, crosses 1512 on 3674 and falls on 3683 at −307.780701. He can steer on 3684 but is already near Z −2280 and still has positive Z velocity above 300.

**Changing the time of the second turn.** The [timing model](steer-timing.cpp) supplies each of the 11 successful early headings +1120…+1130 after 3629. Independently replace facing after any completed sample 3650…3683 with any 16-bit value. Run to the first same-quarter upper contact pair 903 then 1034/1038, a drop, an unsupported step or 3684. Repeat with a simultaneous sign reversal. Each group has 24,510,464 trials. With the original sign only the [previous 30](position1136.md#connecting-the-two-searches) produce the pair, all after the change on 3674. The smallest change in motion direction is 24,636 yaw units, about 135.33°. Reversing the sign yields 30 pairs at the same timing, all at negative launch speed.

The JP comparison at +1130 uses either −7408 with the original speed or +25360 with its sign reversed after 3674. Both reach the same T11 point and land on 1033. With the usual sticks the positive launch produces airborne butt slide at +306.555 on 3683. The negative launch goes into freefall at −304.174. By 3690 their Z positions differ by 44.84 units. Equivalent ground travel does not ensure the same finishing action.

## The 1508 alternative from an actual controller position

The [short return](short1191.md) suggests testing the turn two movements after 1191. For the first prepared precursor at (1385, −6109), the nearest of 37,318 positive incoming cases in the table screen misses by 62.036 horizontal units at +282.057, yaw +26439. Requiring yaw within 512 of +19774 gives a closest miss of 160.261 at +273.958, yaw +19854. The closest negative 1508 arrival two movements after 1191/1192 misses the new (1707.619, −5572.384) point by 122.614 at −276.619. JP reproduces those three controller approaches with A held.

A better way to select a target is by where the **next reflection** would send Mario. From 9,865 negative-speed 1508 arrivals, try each of −7408…−7394 once. Of 147,975 supplied trials, 68,385 turn immediately on 1189/1190. None reaches the pair in ten modeled movements. The closest exit misses the 5057 target by **0.00836**. JP confirms the near match and a pickup after two changes to the game state.

The full controller turn order from the chute is **770 → 779 → 770 → 1130 → 1139 → 997 → 1198 → 1191**. On 3691 the stored camera request is still active. The calculator's **Reach 1508 via 997 and 1191** study compares centered input, B, Z and C-up on 3692. All four advance to 1513 with the same facing in both A histories.

| Sample | Input or supplied change | Result |
| --- | --- | --- |
| 3602–3627 | Use the side template with (−8, 107) on 3602 and (31, −6) on 3603. Finish with (−67, −127), C-up (−57, −125) and (0, −120) on 3625–3627. | Controller chute entry at −357.376862, yaw −5747. |
| 3689 | Center after 3627. | 1191 at −295.376862, yaw −28883 after 997 and 1198. |
| 3691 | Keep centering. | Controller arrival on 1508 at X 1851.240112, Z −5665.542969, −293.376862, yaw −28883. |
| 3692 | Without edits Mario reaches 1513. **Supply −7408 after 3691** instead. | Turns on 1189 at X 1899.434448, Z −5801.995605, +292.376862 and the exact −14242. At this speed he hits 1034 without the pair. |
| 3696 | **Supply +314.576599 after 3692** and center. | T11 at +310.576599. Mario lands on 1033 on 3698. |
| 3699 onward | Play the usual 5057 ending 16 samples later, changing only 3699 to (72, 80) and 3704 to (69, 83). | Airborne butt slide at +308.387. With inherited A, box 3757, child 3766, pickup 3869. A up reaches the pair and misses the box. |

The controller prefix never changes position by hand. The two interventions occur on **different updates**. Supplying the larger speed before the wall would also change the collision point. The direction change here is 21,475 yaw units, 117.97°. The additional speed at the exit is 22.199738. These are sufficient changes for this replay. No lower bound on all successful inputs follows.

With +314.780701 supplied at the same exit, the adjusted ending also collects. The unadjusted ending reaches the pair but stays in grounded butt slide at +303.146 on 3699 and misses. The stored slide yaw at the controller point is −5747, compared with −31786 on 5057. Camera yaw also differs. The distinction matters when repeating the earlier stick sequence.

### How much speed is missing here?

The [local search](cost1508.cpp) starts at either the controller 1508 position or the assisted 1189 exit. At their observed speeds, all 65,536 headings at each point give zero pairs over the screened movements. From 1508 take one initial step, then the same up to seven movements tested from the exit. The initial step sets up the comparison and is outside the pair test.

* From the exit, try +280…+330 by 1/128 with facing −14600…−13900. Of 4,487,101 trials, 560 give a positive pair drop with X ≥ 919. The lowest sampled exit speed is +314.578125.
* Before 1189, supply each corresponding incoming speed −281…−331 with yaw −8000…−6900. None of 7,047,501 trials produces the pair in this window.
* At the exit at yaw −14242, JP with inherited A tests all 257 binary32 speeds in [+314.5703125, +314.578125]. Only the final 51 give the pair on movement four. The first of these is **+314.57659912109375**, used above. This is a local interval result. The test does not establish monotonicity or exclude disconnected ranges.

## What to try next

Work backward from the exit on 1189. Find a **faster 1191 approach with a different position two moves later**, so the greater speed on 1508 still intersects 1189 at the right place. Retain the landing comparison on 3699. Simply adding speed at the existing point on 1508 failed the local grid. The early braking case is useful for testing an action that can sustain a second fast update. The [1062 shortcut comparison](detour1062.md) also highlights the 997/1009 split.

## Reproduce

Use the [JP setup](../../docs/guide.md) and private opening movie. The [calculator](../../docs/wall-orders.md#searching-controller-inputs) has five controller studies covering 1410, the 1508 approach without edits, air after 1512, the closer 1062 line and the shorter 997 line. The supplied changes use separate scripts.

```powershell
$f = "$pss/instrumentation/fast-reset"
& $python -B "$f/regain3629.py" $movie --full
& $python -B "$f/steering-window.py" $movie
foreach ($t in 3628,3629,3673,3674) {
    & $python -B "$f/steering-window.py" $movie --sweep $t
}
& $python -B "$f/steering-window.py" $movie --sweep 3673 --short
```

In Ubuntu-24.04, with the existing [surface dump](../late-1042/search/README.md) and the same local tables as the last command of [to997](to997.md), run from the workspace.

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/steering-window
for name in steer-timing floor1512 cost1508
do
    g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include \
        "$f/$name.cpp" -o "build/pss-tyler/steering-window/$name"
done
cd build/pss-tyler/corner-study
../steering-window/steer-timing all
../steering-window/cost1508
../steering-window/floor1512
../steering-window/floor1512 ../air1044/starts ../angled-downhill/gen.starts ../angled-downhill/all.starts \
    ../before1190/variants ../late-branches/short ../positive-join/kicks \
    ../positive-join/varied ../fork-kick/kick ../into-1194/new \
    ../into-1194/delay ../into-1194/exact ../access1181/fresh \
    ../lip-early/starts ../lip-early/fine ../short1190/new \
    ../short1190/fine ../short1190/cam ../short1190/zoom \
    ../join1041/fresh ../lip-walk/both ../side1026/walk \
    ../side1026/lip-jump ../walk1205/aim ../walk1205/zoom \
    ../walk1205/lip-attack ../walk1205/neighborhood ../walk1205/other \
    ../walk1205/outer ../fast1205/starts ../bend-inputs/starts \
    ../fast-join/starts ../fast-join/tune ../to997/aim \
    ../to997/tune
```

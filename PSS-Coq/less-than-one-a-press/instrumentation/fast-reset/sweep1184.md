# Nine moves from 1184 to a westward crossing

**Turning around on the other side of the finish room cuts the return from 24 movements to nine.** The controller can take 1201 → 1184 → 1190 → 1509. Mario reaches the floor at −286.184, a gain of 10.300 in speed magnitude over the [previous westbound return](west1509.md). The trade is the direction. Only 75.059 units of velocity point west, down from 217.492. He goes right past the place where the [successful comparison](front1191.md#the-direct-finish) supplied a facing.

These JP replays use the ordinary window warp after the prepared castle approach, Kieran’s opening and the floor 982 charge. nim identified T11. Both inherited A and A up give the same checkpoints. Neither history presses A in PSS. No position, action or yaw is supplied in the stage.

## The short return

Follow fast44 through 3606 with C-right on 3604, preserving the stick. Walk west for three updates before turning back and rounding the east corner at 733. Keep walking along 696 toward the chute. The [short input row](sweep1184.pads) gives all the exact polls through 3632 as triples of button bits excluding A, X and Y, starting on 3585. The [replay](sweep1184.py) appends C-up with (19, −37) on 3633 and (0, −120) on 3634, then centers the stick.

| Sample | Action or turn | X, Z | Signed speed | Facing |
| ---: | --- | ---: | ---: | ---: |
| 3633 | Walking on 1783 | −5816.739, 4173.704 | −355.184 | +6827 |
| 3634 | Decelerating on 782 | −6035.947, 3897.499 | −354.184 | +6827 |
| 3693 | 1184 | 132.832, −6742.443 | +295.184 | +13879 |
| 3699 | 1190 | 1669.870, −6190.885 | −289.184 | +30007 |
| 3702 | 1509 | 1446.897, −5370.498 | −286.184 | +30007 |

The turns after C-up are 779 → 770 → 779 → 770 → 1130 → 1140 → 1008 → 1201 → 1184 → 1190. On 3702 Mario’s X and Z velocities are −75.059 and +276.165. The gap to the direct position on 1509 is 372.455 horizontal units. The first-person request and input are both still active. For the negative-speed counterpart of the comparison’s direction, the [last-turn test](../../proofs/Return1509.v) needs positive incoming speed and facing +25135…+25150 on 1190. The approach uses +13879. No pickup has been demonstrated at the negative-speed counterpart.

## Other controller checks

| Input row | Checkpoint | Signed speed | What changed |
| --- | --- | ---: | --- |
| first | 1509 on 3702 | −285.992 | Varying the earlier flight led to the same nine-move return. |
| bank | 1190 on 3694 | +294.184 | The shorter order 1128 → 1211 → 1000 → 1184 → 1190 reaches the last wall facing −1241 on exit, with little westward travel. |
| left | 1509 on 3716 | −271.850 | Returns west to within 201.485 units of the direct position through 1037 and 1190. |
| near | 1509 on 3713 | −275.627 | Within 203.304 units of the direct position. |
| fast | 1509 on 3674 | +316.587 | Reaches X 1221.518, Z −5667.028, facing +8508. Still moving east. |
| drop | Freefall on 3708 | −280.270 | Leaves near X 956.560, Z −5556.374 after the long loop via 1191. |

The [30 movement alternatives](controller_transitions.py) were tried one poll before C-up, at C-up and one later, then separately on the late 1184, 1189, 1190 and 1191 turns through each checkpoint and on its last two samples, counting each start once. Check through three updates past the target or exit. Across both A histories, 840 of 1,260 early trials changed motion. Of 1,680 late trials, 84 changed motion, all on the freefall example. On the short line none of 240 late changes affected motion. No trial produced a westward sample on 1509 at speed magnitude 306 or above after 3659, or the paired upper T11 push or a box event in the compared windows.

## Scope of the calculator

The first two banks vary the flight from 3585–3599 jointly with the approach to the landing and turn. The mirrored bank starts with three, four or five walks toward the west before steering back toward 733. The third bank keeps fast44’s flight and varies the timing and depth of the turn. Each prefix comes from inherited-A JP play. The [calculator](sweep1184.cpp) projects the last flat walk and takes one stick per intended angle from the existing lookup, grouping equivalent final turns and then identical post-walk positions and headings within a prefix. It continues first-person deceleration to the first drop, unsupported movement, an update starting below 255 speed magnitude or sample 3795. Modeled starts and visits may repeat. The full screen is a finite model, with the selected routes checked against the game.

| Bank | JP prefixes | Projected walks | Through 1184 | Westward updates on 1509 after 1184 |
| --- | ---: | ---: | ---: | ---: |
| Both initial walking directions | 21,491 | 4,679,593 | 597,485 | 5,704 |
| Mirrored turn | 8,239 | 1,668,200 | 21,749 | 669 |
| Tuned mirrored turn | 4,606 | 955,324 | 23,220 | 2,170 |

No ordered upper T11 pair appeared among 7,303,117 rows. No westbound 1509 update or first drop after 1184 reached 306 speed magnitude. This cutoff is a search goal, not a universal minimum. The highest first-drop magnitude after 1184 remained 302.784.

## Why aiming the short return differently won’t suffice

[Road1184.v](../../proofs/Road1184.v) checks two restrictions in JP and US.

* Start within 120 horizontal units of any point on 1184. Take two straight legs, with one ordinary reflection within 120 of 1189 or 1190. Aim for X 1212…1232, Z −5677…−5657 and facing −14032…−14017 at positive speed or +18736…+18751 at negative speed. Allow up to 120 extra in X + Z on the first leg, 50 in X − Z and 100 in X + 3Z on the second, as in [the earlier test](../../proofs/Return1509.v). The turn needs a starting X + Z above −4254. On 1184 that sum is at most −6600. Even allowing 170 for the 120-unit radius leaves it at most −6430. No choice of speed or initial heading bridges the gap. A turn elsewhere, steering during a leg, larger pushes or another target can change the result.
* What if the road itself lets Mario take off? Among the 48 triangles numbered 1471 through 1518, any two surface points at most 225 horizontal units apart differ in height by at most 75. With at most one unit of height error per end, finite values and the new reported floor in [−8192, 8192], the game's binary32 test for a drop over 100 is false. The proof checks all 2,304 ordered pairs per version. It separately checks projected support on the integer road sections in the file. This does not establish which floor the game selects, or cover leaving the road at a rail.

The [earlier airborne approach](launch1184.md) takes a different tack. Mario can miss 1026 and fall, but his current line is already moving away by the time steering returns.

## Reproduction

From the workspace root in PowerShell, the named checks use the included pad rows without regenerating any searches. To reproduce the three banks, use the same local angle table under build/pss-tyler/joint3603 as [the previous calculation](west1509.md#reproduction).

```powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $py -B "$f/sweep1184.py" $movie --named --menu
& $py -B "$f/sweep1184.py" $movie --generate 3700
& $py -B "$f/sweep1184.py" $movie --generate 1600 --mirror
& $py -B "$f/sweep1184.py" $movie --generate 5400 --tune
```

In Ubuntu-24.04, also from the workspace root, use the existing corner-study surface dump and JP trig tables.

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/sweep1184.cpp" -o build/pss-tyler/sweep1184/screen
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=2
../sweep1184/screen > ../sweep1184/best
../sweep1184/screen ../sweep1184/east-seeds > ../sweep1184/east-best
../sweep1184/screen ../sweep1184/tune-seeds > ../sweep1184/tune-best
```

From PowerShell use `--summary` in place of `--named --menu`, optionally adding `--mirror` or `--tune`. An individual replay from the generated rows takes the prefix ID, stick X, stick Y and checkpoint, for example `--tune --test 19 19 -37 3702`.

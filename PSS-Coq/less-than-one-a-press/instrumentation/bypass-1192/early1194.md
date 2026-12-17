# The early 1194 → 1038 → 1189 shortcut

**The speed budget works if Mario can turn twice.** From the [controller return on row 6249](road-west.md), changing only facing at samples 3654 and 3672 gives 160 successful JP pickups with inherited A. Neither heading change has been produced by controller inputs. The earlier fixed shortcut with yaw −6858 arrives one update sooner but needs another **21.531067** speed for the straight crossing tested here.

nim identified T11. Kieran made the reference movies. The [JP verifier](early1194.py) uses the prepared castle approach, ordinary window warp and the floor 982 charge. No fresh A press occurs. Sample labels mark completed updates.

## Two changes of facing suffice in prepared play

Use the `via1135` controller template from 3585, replacing the 3602 stick by (−117, 34) and the 3607 C-up stick by (8, −29). Center after 3608. The route turns on 1007 at 3652. At 3654 Mario is at (−1510.150879, −3000.885986, −4324.123047), moving at −333.557129 and facing +9468. Ordinarily he turns on 1204 at 3655.

For the assisted test, supply the first facing at the end of 3654 and the second at the end of 3672. Everything else stays as played, including position, speed, camera, action, floor and stored slide angle.

| First facing | Natural facing after 1189 | Second facing | Combinations |
| ---: | ---: | ---: | ---: |
| −6650 through −6642 | −7170 through −7178 | −14352 through −14337 | 144 |
| −6641 | −7179 | −14336 through −14321 | 16 |

With the first listed value for each change, the intermediate states are

| Sample | Event | X, Z | Speed | Resulting facing |
| ---: | --- | --- | ---: | ---: |
| 3664 | Turn on 1194 | 384.843, −6749.088 | +323.557129 | +4056 |
| 3668 | Turn on 1038 | 919.797, −5710.937 | −319.557129 | −14480 |
| 3672 | Turn on 1189 | 1904.025, −5794.219 | +315.557129 | −7170 |
| 3675 | Floor 1510 after second change | 993.839, −5614.623 | +312.557129 | −14352 |
| 3676 | Airborne from 903 → 1034 | 919.348, −5598.189 | +311.557129 | −14352 |

The adjusted [finish inputs](road-west.py) replace sticks 39 through 42 after launch with (−118, 0). Mario lands on 1033 at 3678 with `slideYaw` −32180. Z on 3735 precedes the box reaction on 3737, the appearance of its child star on 3746 and use of that exact child in action 0x1904 on 3849. **All 160 inherited-A tests collected.** All 160 A-up tests landed and left the box intact. Omitting the second change at each of the ten first headings misses the pair through 3676. Keeping the original approach and supplying only −14352 or −14336 at 3672 also misses.

## Can controller inputs supply the first turn?

The [controller test](early1194-controls.py) confirms uninterrupted deceleration from 3608 through 3656, with first-person input set, camera request 0x2000 active and camera mode 9. In `update_mario_inputs` the active request causes first-person input when the action permits it. In `act_decelerating` that input skips the analog walk, attack, crouch and slide transitions. The wall then decides the new heading. In this case 1204 gives +18536.

The following tests preserved the recorded position, velocity, speed, facing, action, floor, first-person input, camera request, camera mode, slide yaw and wall order.

* With inherited A, try all 65,536 raw sticks separately on 3654 and 3655 with no other buttons, and all 65,536 pairs of B, Z, L, R and C-button masks on those two updates with opposite diagonal sticks.
* From each update 3649 through 3656 hold, pulse or alternate each of 256 masks with its complement while cycling sticks. Test inherited A, release at the first changed update, or A up throughout. This gives 18,432 sequences. Also test pausing and resuming at each of the eight updates in both fixed A histories.

The [earlier controller search](early1194-starts.py) varies C-up timing from 3604 through 3610. Of 5432 combinations of timing, sticks and B/Z with C-up, 193 reached the fast deceleration filter within three updates. Those gave 11 distinct starts, all via 3607 with heading zero. Densifying the 3607 walk with 372 representative sticks added 224. With the [jump kick](../fast-reset/kick-return.py), 307 landings and 6270 subsequent walk trials added 2077. The first filter uses magnitude at least 330. The two refinements require speed below −345.

The [static screen](early1194.cpp) follows all 2312 starts through 3720 or until the first drop, unsupported update or starting magnitude below 300. It found 96 turns on 1194. None was followed by a turn on 1038 as the next reflection. Neither 903 → 1034 nor 903 → 1038 occurred in one upper movement query. Two [JP checks](early1194-near.py) show why the individual ingredients can mislead.

* Changing just the 3607 C-up stick to (13, −54) gives **−333.557129 and yaw −6816 at 3654** via a 1061 turn. That yaw is in the range of interest, but the XZ position (−4429.144, −4112.712) is 2926.638 from the needed approach. Both A histories reproduce it.
* In the kick branch, use (9, −46) at 3607 then B and C-up together with (−6, 112). With inherited A this gives a jump kick and −367.992767 at 3624. The turn on 1194 at 3683 reaches (578.401, −6724.987), 195.053 from the prepared 1194 position, at **−308.992767 and yaw −24158**. The same sticks with A up give moving punch and zero speed at 3624.

## What the supplied-heading search covers

On the [static ground model](../late-1042/search/README.md), try every 16-bit heading at the actual 3654 state. Require the first three sign-changing turns through 3678 to be 1194, 1038 and 1189. The successive counts are 1456, 672 and 579. The 579 first headings range from −6944 to −6331 with gaps and give 109 distinct XYZ/speed states. The natural final facing is −13820 minus the first heading.

* After 1038 and before the next reflection, test headings −9664 through −6064 by 16 and each one plus 15, on negative states above −324. Look for 1189 as the next turn within six updates and a direct airborne pair with corrected X ≥ 919 within six further updates. There were 2546 such turns in 1,116,892 trials and zero qualifying launches.
* After 1189 and on up to three further updates before another turn or drop, try 49 heading bins within ±384 of the bin aimed at (917.5, −5598.5). Follow through eight updates while starting speed is at least 307, stopping at a turn, drop or unsupported step. Of 85,113 trials ten gave the airborne pair with X ≥ 919. They supplied the ten first headings above. The JP verifier also tests all low four bits of each successful second heading.

These screens leave earlier changes, additional turns, action changes and other landing geometries open. A useful next target is a **different contact immediately after 1038**. An ordinary 1189 reflection from the successful approaches sends Mario about 39° away from the demonstrated finish direction.

## A conditional minimum from the older −6858 shortcut

Supply −6858 at 3654. At 3671 Mario leaves 1189 at (1889.0225830078125, −2253.903564453125, −5819.63330078125), +316.55712890625 and yaw −6962. Changing only facing to −14033 pushes the third update's raw X down to 981.572, triggering earlier wall contact. The static model found no qualifying direct airborne pair on any of the 4096 headings through ten updates before another turn. A four-update search over exit speeds +310 through +355 by 1/128 and yaw bins −15104 through −12160 gave 89 candidates.

**At this fixed XZ, the smallest qualifying launch speed in the tested straight model above +305.95 is +335.08819580078125.** The [binary32 interval check](early1194-limit.py) and JP replay agree at that endpoint. This is a conditional Python result outside Rocq. It does not bound launches from different positions.

Use the [road crossing assumptions](road-west.md#how-low-can-the-straight-return-go) with fixed start XZ. Allow any positive number of uninterrupted quarters on 1506–1511, no earlier pushes, one heading, positive speed falling by one each update, and separately rounded binary32 movement. The last quarter starts on 1510 or 1511 with X ≥ 993 and Z ≤ −5614. Its raw query must have X in [916,919] and Z in [−5600.44,−5597]. Test all 4096 sine bins and binary32 launch speeds from +305.95 through +335.09375. At most 11 quarters fall short in X. At least 14 overshoot in X or Z. For 12 and 13 quarters propagate intervals in X and −Z, using the extreme grades of every triangle that could support the truncated positions. Bisect speeds down to 1/32768. Only 12 quarters and the bin starting at −14064 survive.

In JP supply **+338.08819580078125 and −14064** at 3671. The 903 → 1034 query on 3674 begins at X = 918.999755859375, Z = −5600.24365234375. The [single finish](../sequence-entry/README.md) lands on 1033 one update later and collects the box child at 3846 with inherited A. A up lands and misses. The same outcome holds at +338.09375 and −14064 or +338.25 and −14048.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace root.

```powershell
$study = "$pss/instrumentation/bypass-1192"
$out = "build/pss-tyler/early1194"
New-Item -ItemType Directory -Force $out
& $python -B "$study/early1194-controls.py" $movie --full
& $python -B "$study/early1194-starts.py" $movie "$out/starts"
& $python -B "$study/early1194-near.py" $movie
& $python -B "$study/early1194.py" $movie
& $python -B "$study/early1194-limit.py" build/pss-tyler/corner-study/surfaces
```

For the optional static screen use Ubuntu-24.04 with the same surface dump as the earlier route.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/early1194.cpp" -o build/pss-tyler/early1194/early1194
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=4 ../early1194/early1194
```

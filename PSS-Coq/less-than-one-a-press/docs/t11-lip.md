# Which speed does the last flight actually need?

**[Current results](t11-routes.md)** Larger turns now work below +270. This page records the +2624 schedule and the earlier launch bounds.

**[Follow-up to the +2624 schedule](t11-turns.md)** A different ground input of +2768 and changed air turns work across the entire patch at +270.209228515625. Coupling ground loss to the edge check also raises the necessary incoming speed to +252.66302490234375 with a 275-unit early wall allowance. The +2624 thresholds below still apply to that fixed schedule.

**At +270.853790283203125 the +2624 program reaches the low ground-pound target from every point of the small landing patch.** Its center first works at +270.853271484375. These minima are exact for those fixed inputs in the static calculator. With other inputs, the necessary speed for the broader ordinary flight class is only bounded below by **+252.10**, assuming at most 275 units of wall correction through the rebound and none after it. That leaves about 18.75 speed to investigate. A controller route from the window to this patch remains open.

The speeds here are measured **before** the grounded slide on 1033. Use the [same 66,177 binary32 positions](t11-further.md) with center (680.3411865234375, −2348.819091796875, −5775.42578125), X within 1/64 and Z within 1/32. The incoming velocity points along facing −13863. The uncapped ground movement must still be available. Assume inherited A and no new press.

## What happens one speed step too slowly?

The first three grounded quarters stay on the road and the fourth crosses the edge. On the +2624 program, Mario then heads toward 1417. At +270.853759765625, the corner with maximum X and minimum Z hits wall 1374 in **quarter one of air movement 23**. The difference between the surface angle and facing is 25,031 yaw units, 455 past the hard-contact limit. Replaying the remaining quarters reveals no replacement landing. Floor 1653 stays more than 4,808 below. The center fails the same way at +270.853240966796875. An extra 1/32768 at each point gets past this obstruction.

At the first speed that works for the whole patch, the projected center bounces on movement 33 quarter 4 at (−6345.202, −4124.917, −816.106), with speed +263.141 and facing −3323. It enters freefall over 1585 on movement 48. After 58 air movements Mario can press Z at (−6465.711, −4387.417, 5685.928), speed +262.824. Even the farthest point across both input interpretations is within 116.571 of the target center. The strict radius is 117. This line uses the rounded [disk test](../proofs/BoxStar.v) beyond the earlier inner square.

## Fixed programs

The [checker](../instrumentation/fast-reset/t11_fixed271.cpp) freezes each of the [three input sequences](../instrumentation/fast-reset/t11_further.cpp) once at its original speed. It tests both the ideal relative directions and the raw stick schedule with the archived camera yaws. It never chooses a replacement input to compensate for a changed flight. The thresholds match under both interpretations.

| Ground bin and reference program | Target checked | Binary32 speeds checked | First at center | First over the whole patch |
| --- | --- | ---: | ---: | ---: |
| +2624, `radius()` at +270.875 | Disk | 10,472 | 270.853271484375 | 270.853790283203125 |
| +2592, `phases()` at +271 | Inner square and disk | 9,634 | 270.9866943359375 | 270.987548828125 |
| +2640, `plan271()` at +271.25 | Inner square and disk | 25,221 | 271.23443603515625 | 271.23492431640625 |

For each row, every speed between the first possible takeoff and the reference speed was tested in increments of 1/32768. Every rejected lower speed in that interval has a specific failing center or corner. The first speed passing those five tests also passes all 66,177 positions. No uncertain interval is counted as a point failure. The minimum for success **somewhere** on the patch may be below the center value. The separate +2560 variant at +271 succeeded from the center and failed part of the patch.

[Fixed-program output](../instrumentation/fast-reset/t11-fixed271.txt) includes both immediately lower failures. The +2592 program also hits 1374 on movement 23. The +2640 example misses the pickup radius. We require the same ordinary fourth-quarter takeoff onto 1653, the static air-step rules, no visit to Z ≥ 5653 before movement 58, and freefall with the [early pickup clock](box-star.md). The calculator rejects a hard quarter contact immediately. A subsequent same-update landing could matter in other cases. The full game object loop and camera response remain unverified.

## Changing the first stick

[Interval calculation](../instrumentation/fast-reset/t11_lip.cpp) gives the first incoming speed allowing a takeoff **anywhere** in this patch. At equality, the calculator asserts an actual quarter-four exit from the corner with minimum X and maximum Z. A departure alone does not establish a finish.

| Relative ground bin | Raw stick with camera +992, stored yaw −14480 | Lowest takeoff speed |
| ---: | --- | ---: |
| +2560 | (−127, −48) | 270.856964111328125 |
| +2592 | (−126, −48) | 270.706024169921875 |
| +2624 | (−122, −47) | 270.555450439453125 |
| +2640 | (−127, −49) | 270.4803466796875 |
| +2816, earlier archive | (−121, −49) | 269.65972900390625 |
| All directions and magnitudes | (−49, −127) at +11904 attains the threshold | 246.806182861328125 |

The last row includes all 4,096 direction bins, all binary32 normalized magnitudes from 0 through 1, and nonnegative incoming speeds starting at zero, including speeds below +1. The check encloses the direction-dependent friction, sequential sideways changes, normalization with its zero branch, slope impulse, support selection and both wall probes. Each smaller speed box stays supported for four quarters. An undecided probe causes subdivision. The corner at equality reaches the first unsupported column, as shown in the [takeoff and timing output](../instrumentation/fast-reset/t11-lip.txt).

## Costs that survive changes to the whole program

The position alone allows deceptively slow trajectories. To ground pound, Mario must recover freefall. A bounce starts him at +37.5 vertical speed. He must open more than 500 units of clearance while still carrying enough horizontal speed. The strongest condition comes from needing to steer toward positive Z on time. It is expensive to make that turn after spending so much of the flight traveling west.

| Cumulative length of horizontal wall corrections | Minimum necessary incoming speed, rounded down |
| --- | ---: |
| None | >253.28 |
| Up to 116 through the bounce, none later | >252.78 |
| Up to 275 through the bounce, none later | >252.10 |
| Up to 400 through the bounce, none later | >251.57 |
| Up to 116 anywhere, including after the bounce | >247.09 |

The first whole-patch +2624 and +2592 flights use at most 274.246 and 272.789 units respectively. All correction occurs before or at the rebound. The +2640 flight uses at most 115.738. Thus **the 275-unit row includes all three programs**. With the +2640 rebound constrained further to X −6389 through −6387, Z −778 through −776, facing −3400 through −3370, 132 quarters to the rebound, 14 movements before the freefall check and 25 movements to Z, the 116-unit early-only bound rises to >261.40 even if the first stick changes. Unrestricted post-takeoff corrections retain only the takeoff bound here.

### What is proved and what is calculated?

[Rocq](../proofs/RailLip.v) verifies the shared plane of 1410, 1417 and 1585 on both generated meshes. For the ordinary terminal-speed first fall and one rebound, the theorem turns the pickup condition into 127–156 quarters before rebound and at most 26 completed air movements after it, among the first 29. It relates rebound height to Z and the final low target. Its per-turn speed penalty follows from [RailAll](../proofs/RailAll.v) and the binary32 steering tick. Its projection lemma bounds total travel using the same sequence of turns and speed costs. The final numerical tables are external calculator results. Rocq does not verify the C++ enumeration.

The calculation uses these assumptions and bounds.

1. Start the flight with vertical speed zero, allow −4 gravity down to −75, and take one ordinary rebound. Let `p` count quarters through contact, `k` the completed movements from the rebound to the freefall check and `n` the completed movements from rebound to Z. Allow 80 units of upward snap at contact, 0.5 for projected height errors, and up to 29 later movements. For incoming speeds below +256, the ground calculation bounds any qualifying fourth-quarter launch by X ≥ 435, Z ≤ −5700, Y between −2400 and −2390, and speed between +220 and the incoming speed. This smaller speed range suffices to exclude the lower values in the table. The broader envelope through +271.25 permits X ≥ 420, Z ≤ −5695, Y from −2406 to −2385 and up to +1.5 speed gain.
2. Use a live upward support when testing freefall. [RoryApproach.road_drop](../proofs/RoryApproach.v) and [NearFinish.room_geometry](../proofs/NearFinish.v) bound the floor drop and the lowest live support. With two height units of tolerance, let `rise(k) = 39.5k − 2k²`. Reaching freefall requires positive-Z progress of at least `((498 − rise(k)) × 4825 − 2905) / 456 − 2.001`, allowing for truncated columns. This leaves 235 candidate timing triples under the above bounds. The earliest usable freefall check can precede the Z input by several movements. A death-plane check is outside this test.
3. For each timing, optimize several weighted sums of westward and downhill progress before and after the bounce, including the required travel before the freefall test. Dynamic programming retains all 4,096 heading bins, starting within 512 of incoming facing. A turn between bins separated by `j` bins costs at least the speed penalty associated with `max(0,16j − 15)` units of steering. The remaining weight multiplies that penalty because it persists through later updates. Freefall fixes the facing and allows lateral motion. Use the high-positive branch, a speed change between −2.86 and +0.16 per movement, two total projection units for roundoff, and the stated cumulative wall allowances. These checks give necessary conditions. A trajectory surviving them can still fail the actual quarter-step collisions.
4. With no live-support clearance requirement, the broader distance and height test alone falls below the takeoff threshold. This calculation leaves other supporting floors, earlier actions, different camera histories and other pickup timings open. It does not demonstrate entry to 1033, a controller-only completion or a global minimum.

## Reproduction

From the PSS proof directory on Ubuntu, use the [existing static tables](rail-all.md#reproduce-the-result). No emulator or prepared game state is used.

```bash
f=instrumentation/fast-reset
for name in t11_lip t11_fixed271
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
    (cd build/t11-static && "./$name" ../../instrumentation/fast-reset/t11-waiting.csv) > "build/$name.txt"
done
diff -u "$f/t11-lip.txt" build/t11_lip.txt
diff -u "$f/t11-fixed271.txt" build/t11_fixed271.txt
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.RailLip rail_lip_checked PSS.Proofs.Back1585 back1585_checked \
  PSS.Proofs.RailAll rail_all_checked
```

The audit at `build/audit/20270101-121118-pvt27qtg` passed the build, source, proof-hole, link and assumption checks on Coq 8.16.1 and CompCert 3.15. All 246 modules were linked and each selected theorem used four allowed foundations.

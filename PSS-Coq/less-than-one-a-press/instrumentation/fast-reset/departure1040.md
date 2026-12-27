# How fast can Mario leave floor 1040?

**From the fastest landing tested, five stick pairs tie at +122.1363525390625 on 546.** That speed comes from normal JP controller play in PSS, following Kieran’s opening. The hold starts before the window warp for inherited A. The A-up replay has no A press either. Castle setup may be prepared. Each run uses the same [+118.478394 rail crossing](carry544.md) on 524. Neither the clock nor the floor ID specifies a unique landing.

## Reproduce the speed line

Keep the [crossing inputs](carry544.md#exact-inputs) through 524, then use the following raw pairs from left to right. Keep the chosen A history with no extra buttons.

~~~text
525  (−70,101) (−65,105) (−60,108) (−46,114) (−43,115)
530  (−48,113) (−41,116) (−36,117) (−31,118) (−25,119)
535  (−21,120) (−15,121) (−10,121) (−38,116) (−16,121)
540  (−14,121) (−16,121) (7,121)   (7,121)   (7,121)
545  (7,121)   (15,80)   (0,121)   (0,121)   (0,121)
~~~

The takeoff stick (15, 80) improves the [initial speed search](lip1040.md) by one step of single precision, 1/131072. The other four ties were (16, 88), (17, 96), (18, 104) and (20, 121). At the maximum the intended direction uses bin 4095 relative to the stored slide yaw of −32391. Mario faces −31135 on 545. Treating those two headings as identical would choose the wrong input.

## Three different starting states

The [JP script](departure1040.py) checks all 65,536 raw stick pairs on 546, without extra buttons, for each landing and each A history. That is 393,216 input trials. Every pair gave airborne butt slide. The results for speed, yaw and the intended relative direction bin agreed between histories. Sticks attaining the maximum are counts from the replay. The extrema need not include every yaw in between.

| Approach to 545 | Speed at landing | Best speed on 546 | Ties | Example | Observed facing range |
| --- | ---: | ---: | ---: | --- | --- |
| Original | +119.439812 | +120.97322082519531 | 10 | (18, 121) | −31815 to −30795 |
| Close pass approach | +119.897316 | +121.43054962158203 | 32 | (13, 70) | −31761 to −30746 |
| Fast approach | +120.603706 | **+122.1363525390625** | 5 | (15, 80) | −31647 to −30623 |

On the fast approach, (96, 9) realizes −31647 at +120.067871 and (−125, 33) realizes −30623 at +119.939507. These use the full 512 units of ordinary grounded adjustment in opposite directions. The fastest departure faces −31141.

## When to change the stick

On 546 the slide leaves the road on the first quarter step. On 547 the airborne handler starts steering relative to facing. Here is what happens if we keep the same fastest release and steer for three updates. Each row ends on 549.

| Sticks on 547, 548, 549 | Speed | Yaw | X | Z | Floor below |
| --- | ---: | ---: | ---: | ---: | ---: |
| (121, 0), (121, −9), (121, −12) | +118.086357 | −32677 | 1257.733 | −5649.166 | 1509 |
| (0, 121) three times | **+122.586357** | −31141 | 1221.494 | −5654.642 | 1509 |
| (−121, 0), (−121, −10), (−121, −13) | +118.086357 | −29605 | 1188.649 | −5638.382 | 1510 |

Hard west gains 32.845 units of westward travel in three updates, at a cost of 4.5 speed. The center row passes about 12.384 horizontal units from the 1509 reference. The [closer trajectory](lip1040.md) uses (16, 117) on 546 and later trims. It sacrifices some speed to pass within **0.001381 horizontal units** at +121.867729. Mario remains 157.276 above the road. Maximizing 546 instead from that close approach, then using (0, 121), yields +121.880539 and a miss of about 0.848.

After the fastest departure we also tried 65 steering offsets for each of 12 durations before following facing. In 586 of the 780 schedules per A history the floor below Mario on 549 was 1509. A +5120 offset for seven updates gave +121.705482 on 1494 at 558. No freefall, T11 pair or box-star event appeared through 580 or the cutoff below Y −3600. The [separate landing search](exit1040.md) reaches wall 1038 by bouncing on 1502 and turning on 1191 from the original landing.

## What Rocq optimized

The [connected theorem](../../proofs/LipOpt.v) maximizes **positive forward speed** on 546. Position, yaw and time in the air are separate objectives. The [finite calculation](../../proofs/Departure1040.v) starts with the recorded slide vector, speed, stored slide yaw and camera yaw on 545. The exact single-precision words of all three snapshots are in the file. They are inputs to the theorem. The JP controller runs establish how to reach them independently.

* The calculation uses the JP mesh at 1040, the arctangent and sine tables, and single-precision rotation, normalization, slope gain and friction. The generated code checks include the order of the X and Z assignments. The second one reads X after it changes. The speed field is computed before the slide vector is limited to 100. The model uses the positive very-slippery branch with unsquished analog input and no intervening velocity change.
* The proof covers every signed byte pair. For maximum stick magnitude it bounds all 4,096 direction bins. For lesser magnitudes it checks the whole interior of the radius-64 disc after the dead zone, including extra integer pairs. A centered stick has zero strength. Each bound has a specific winning raw pair, checked by its Float32 bits. The replay tie counts and action classification are separate observations.
* [AirMaximum](../../proofs/AirMaximum.v) proves that each operation in the ordinary positive airborne speed calculation is bounded by taking a full forward boost. The proof retains single-precision rounding after each operation. In the speed projection it allows an arbitrary heading at every step, so it does not force a landing. From the original and fastest snapshots respectively the exact three-update maxima after takeoff are +121.42322540283203 and **+122.58635711669922**. The JP controls reach both on 549. These are speed statements conditional on three ordinary airborne updates.
* On the fast landing the ordinary slide-facing bound gives at most 512 yaw units either way. The proof checks both endpoint adjustments. The raw controller witnesses above attain the two extremes. There is no assertion that every intermediate facing occurs.

## How much can another approach buy?

Starting from +118.4783935546875 on 524, the 21 ordinary speed updates through 545 allow at most +121.62842559814453. The unsteered speed projection attains this ceiling. It need not put Mario on 1040. The fastest 545 landing tested is about 1.025 below it.

[The wider bound](../../proofs/LipBound.v) allows a different landing after those 21 updates. For the same floor gain it gives a strict upper bound of **+123.19** at takeoff. The [specialization to the launch calculation](../../proofs/LipOpt.v) requires a positive old slide length at most 0.01 above incoming speed, finite rotated components of magnitude at most 512 each, a pre-normalization length of at least 80, and a finite loss factor from 0 to 1.000002. It accounts for rounding when restoring length, adding the slope vector and computing the displayed speed. That leaves less than 1.054 speed above the fastest replay within this family. It is an upper bound, with no claim that +123.19 is attainable.

Different flight lengths, earlier action changes, velocity resets or collisions outside those conditions need independent checks. No theorem here executes the entire game, proves a global controller optimum, or excludes a box-star pickup.

The full discipline audit checked both `departure_1040_checked` and `pss_speed_boundary`. All 94 modules are connected. The replay observations and the limits of the arithmetic model remain separate from the audit.

## Replay

Run these from the workspace with the [guide variables](../../docs/guide.md). The first mode is unbranched through 549, the second compares steering and the last sweeps the takeoff sticks.

~~~powershell
$study = "$pss/instrumentation/fast-reset/departure1040.py"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B $study $movie replay
& $python -B $study $movie steering
& $python -B $study $movie
~~~

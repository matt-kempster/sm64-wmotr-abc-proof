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

Run these from the workspace with the [guide variables](../../docs/guide.md). The first mode is unbranched through 549, the second compares steering and the last sweeps the takeoff sticks.

~~~powershell
$study = "$pss/instrumentation/fast-reset/departure1040.py"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B $study $movie replay
& $python -B $study $movie steering
& $python -B $study $movie
~~~

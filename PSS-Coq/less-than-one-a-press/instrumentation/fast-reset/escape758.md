# Clearing wall 758 at the even finish speed

**Mario can miss 758 on the return trip and keep −370.211304 on 3614.** He stays on the road. The two new JP controller runs reach floor 1508 at exactly −314.211304 on 3670. Unfortunately the same four turns still leave him facing −24158. He needs −7554 for the [255 prepared finishes](../even-1189/README.md), a difference of 16,604 yaw units.

The [previous two-stick search](compareEven.md) established that 758 erased the X differences between its examples reaching 1508. Starting one poll earlier lets Mario escape that correction. The change survives until 3670, though only a small part of it remains.

## Controller instructions

Use the [turn inputs](../incoming-1189/inputs.csv) after the floor 982 charge. Change only the entries below. The castle setup is prepared before the normal PSS warp. Hold A throughout or keep it up throughout. No new A press is used. Kieran supplied the opening and nim found T11.

| Sample | Narrow escape, escape758-0 | Wide escape, escape758-wide-1 |
| --- | --- | --- |
| 3592 and 3593 | Original sticks | (0, −120) on both |
| 3601 | (−56, −80) | (−98, −116) |
| 3602 | (−56, −68) | (−122, −116) |
| 3603 | (−122, −44) | (−113, −20) |
| 3604–3606 | (−3, 0), (1, 2), (1, 5) | Same |
| 3607 | C-up with (−42, −17) | C-up with (9, −31) |
| 3608 | (−42, −17) | Same |
| 3609–3675 | Center | Center |

The narrow line moves just far enough west. The wide line starts at X −5955.637 after the walk. Walls 1648 and 1647 push Mario back to X −5923 on 3609. Neither line has any wall push on 3614. The comparison below uses post-update values. Both runs give the same results with A held or up.

| Controller history | X on 3613 | X on 3614 | X, Z on 3670 | Nearest prepared position in XZ |
| --- | ---: | ---: | --- | ---: |
| Earlier even line | −5848.650 | −5895.000 | 1811.275, −5658.003 | 1.124839 |
| Narrow escape | −5895.574 | −5895.574 | 1811.255, −5658.005 | 1.139686 |
| Wide escape | −5923.000 | −5923.000 | 1810.441, −5658.107 | 1.781259 |

All three have yaw zero on 3613 at Y −4587, Z 4232.734375, speed −371.2113037109375 on floor 1783. On 3614 they reach floor 782 at Y −4567.50048828125, Z 3863.36328125 and speed −370.2113037109375. The subsequent turns are 1135 on 3637, 1008 on 3652, 1199 on 3658 and 1194 on 3665. Both new lines turn on 1187 at 3672 with +312.211304 and yaw −4196.

## What changing only X can do

The [ground calculator](../../docs/wall-ground.js) tried all **57,345 binary32 values of X from −5923 through −5895** at 3608. The spacing here is 1/2048. Fix Y at −4587, Z at 6098.7890625, speed at −376.2113037109375, yaw at zero and starting floor at 1794. Every projection retained its starting X on 3614 and had the other lip values above. Every projection took the same four turns and reached 1508 on 3670 at −314.2113037109375 and yaw −24158. The nearest prepared position was 1.124839 to 1.839092 horizontal units away.

This is a finite calculation under uninterrupted ordinary deceleration. Its check of the 3614 state covers the stated interval at 3614 as well. It says nothing about changing Z, timing, heading, contact type or action. It is separate from Rocq and from the particular positions reached in JP.

## How the search works

The [JP script](escape758.py) measures speed loss and sideways velocity at each of the three air polls on a raw stick grid beginning at −128 with spacing three. At each measured loss up to two it retains the most westward velocity. It matches triples by cost, prioritizes the strongest westward movement and also samples less extreme combinations. Actual JP inputs must reproduce the required landing speed. Delaying C-up to take a second or third aimed walk requires 0.100006103515625 extra landing speed magnitude per additional walk. This compensates for the difference between walking and deceleration. Neutral landing keeps that speed until walking begins.

| Approach | JP walk and C-up tests | Exact-speed deceleration releases | Distinct releases projected | Exact signed speed on 3670 | Of those, on 1508 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original through 3600, one walk | 588 | 588 | 254 | 220 | 210 |
| Two walks | 8,232 | 6,479 | 2,378 | 492 | 390 |
| Three walks | 8,232 | 3,888 | 1,910 | 1,565 | 0 |
| Wide variation, one walk | 588 | 321 | 207 | 207 | 207 |

The initial search uses inherited A. Filtering and grouping use XYZ, speed, facing and floor on release. Hidden states can differ. All retained releases face zero. Taking two walks leaves the best exact-speed result 311.639 horizontal units from a preparation. A third walk leaves at least 928.637. None of the exact-speed projections had yaw −7554.

JP replay reproduced the predicted states at 3614 and 3670 on 13 selected schedules with both A histories. All 26 saved input histories passed an independent replay from the recorded pads. The two featured escapes then received the [30 movement alternatives](controller_transitions.py) at 3607, 3608, 3613, 3614, 3669 and 3670. Of 720 attempts, 598 retained the signed speed target on 3670. All 598 still faced −24158. None produced the T11 pair or a box or star event through 3679 or earlier exit.

## Reproduce

From the workspace root, generate the [forward archive and calculator model](../../docs/bidirectional.md) first. The local JP Wafel interpreter and Kieran’s opening are required.

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$script = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/escape758.py'
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $py -B $script $movie
& $py -B $script $movie --wide
& $py -B $script $movie --replay
```

The input archive is `build/pss-tyler/escape758/new.json`. The interval test writes `interval.json`, and the input comparisons write `trials.json` in the same directory.

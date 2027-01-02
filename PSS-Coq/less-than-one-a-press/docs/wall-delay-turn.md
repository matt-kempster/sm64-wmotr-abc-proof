# A delayed return gets back to nim’s corner

**Mario got within 18.235 horizontal units of the T11 reference after steering along the rail, delaying a landing and charging again.** He was already in freefall. He missed the two walls on the launch update. The next stick input comes too late to make that collision. Pressing Z does put him on 1033, at zero speed.

nim identified T11. Kieran provided the original movies and the opening used here. Each [controller check](../instrumentation/fast-reset/wall_delay_turn.py) starts at the JP level menu, enters PSS with A already held and uses only raw controls from sample 34 onward. Wafel serves as the movement calculator. The [later JP gameplay recording](wall-delay.md#watch-both-routes) verifies the seven-return pass through 4240. The other inputs here remain calculator checks.

## What actually gets past the wall?

Follow the [wall-assisted charge](wall-charge.md) through 4054. Play the [21 oblique sticks](../instrumentation/oblique-982/inputs.csv) on 4055–4075, keeping A down. On 4059 Mario stays airborne over the rail. At 4060 he finally touches down with X velocity **+8.454436**. His next takeoff still has +8.411832 in X. It costs too much speed along Z.

* **Try to go straight through.** With (0, −128) on 4062 the Z velocity is +398.748047. The wall returns him to Z −1828 eight times. C-up gives the same movement. B gives a dive and +383.751495 in Z, again with eight pushes. Z stops him. These button comparisons use that one stick.
* **Go around the end.** Holding (+127, 0) instead from 4061 carries him along 768 and 769. The first progress beyond Z −1828 comes on 4085 with 763 and 769. By then Y is −4984.244, **397.244 below the finish-room floor**, and he's falling. This particular escape is too late. Steering the other way with (−127, 0) from 4062 through 4064 lands on 982, then sends him uphill on his stomach at +87.144.
* **Charge again.** The original oblique sticks bring Mario back to 982 seven times, on even samples 4062–4074. At 4075 he's leaving at −400.912567, but the X component is down to +0.156512. He clears the wall on 4076. A [separate eight-return line](wall-delay.md) retains +4.295 in X after clearing but stops on 695 and 696. Its other two branches reach the same near pass two samples later.

## The two controls that matter after the seven returns

Use the archived [pass](t11-rails-jp.md) controls from 3585 on sample 4076 and continue with that 491-sample offset. Change two things.

1. Hold **(−20, −128) on 4076–4090**. The copied controls hit 695 twice and stop. A little more movement west catches both 695 and 780 on 4090, keeping −388.013702.
2. Use **(−30, −27) on 4094**, the landing in the room. This changes landing speed from −382.679199 to −382.942993, then the camera at 4116 from −3103 to −3141. The same C-up with (−35, −116) on 4117 now gives facing −5830 instead of −5792.

From 4118 through 4204 Mario is decelerating. The late turns include 1194, the 1034 and 1038 pushes, then **1190 → 1037 → 1190**. After that last reflection on 4201 he has +276.942871 facing −12126. The closest completed position to (919, −5600) is on 4205, at X 933.399902, Y −2368.881104 and Z −5588.812988. The distance is **18.234759**, compared to [18.341871 on the earlier line](wall-carry.md). Both have the same yaw. The tiny improvement in position leaves the same problem.

## Why the paired push fails

The [static calculator](../instrumentation/fast-reset/wall_delay_turn.cpp) reconstructs the two quarters from the measured 4204 position and the speed and yaw used on 4205. The first ends on 1510 at X 995.001099 and Z −5615.443359. The second ends over 1653, with no wall push.

| Upper probe on quarter two | What the game needs | What happened |
| --- | --- | --- |
| 903 | X at most 919 and distance within 50 | Inside the band at −46.349609, but 14.399902 too far east |
| 1034 or 1038 | Distance within 50 | Outside the band at −50.667480 |

More speed alone cannot fix this last quarter. With yaw −12126 the first positive speed reaching X ≤ 919 is +336.745850. Then the second plane is already at −63.032227, getting farther away as speed rises.

**A direction target for earlier turns.** For a direct quarter from this exact first-quarter position, take positive speed no greater than 512, floor 1510’s grade, the facing table, no prior displacement and a 903 → 1034 or 1038 correction leaving X ≥ 919. Under those conditions the calculator requires **at least +315.154907 and yaw within −14480 to −13953**. Actual speed was +272.942871. If wall 1190 supplies the final heading with the same four later decelerations and no intervening turn, its incoming facing must be between −7697 and −7170 because the reflection gives −21650 minus incoming facing. The measured approach was −9524. Departing 1190 would require at least +319.154907. These tests do not establish that any such heading, speed and position work together.

The direction calculation uses [T11Sharp.z_needed](../proofs/T11Sharp.v). The pre-push X and Z are inside the lemma’s coordinate range whenever X ≤ 919 here. A corrected X ≥ 919 requires pre-push Z above −5600.42041015625. Only westward headings with positive Z can meet both coordinate tests. For each relevant sine-table bin the calculator finds the first binary32 speed passing both and the 903 lower plane cutoff. The 1034 signed distance decreases with speed, so an initial failure below −50 eliminates that bin. These are necessary filters. This uses a different start from the [Rocq direct quarter minimum](t11-facing.md) of +306.045898 for ordinary facing and the [independent-component slide minimum](t11-minimum.md) of +305.987. No unrestricted minimum follows.

## Is there a late correction?

On 4206 all 65,536 raw stick pairs in an ordinary uninterrupted freefall calculation give one lower push from 903, then no further wall that update. The velocity dot product with that correction is positive, so the ledge check fails. All four floor queries give 1653. The calculated end ranges are X 658.963–668.684 and Z −5450.464 to −5434.858. This finite check assumes no ceiling or action interruption. It uses the wall and floor calculator, with the normal JP run checked separately on the neutral stick.

Adding **Z on 4206** instead leads to a ground-pound landing on 1033 at 4221, at zero speed. A neutral butt slide leaves at +27.077671 on 4234. Neither run hits the box through 4240.

## Reproduce and interpret the screen

Run from the PSS project directory, with the local archived pass available. Use PowerShell for the controller check.

```powershell
& '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe' -B instrumentation/fast-reset/wall_delay_turn.py
```

The 4,207 big-endian (buttons, X, Y) pads from 34 through 4240 on the closer approach have SHA-256 `e43439a20346c38899303b8b54fb3943d32c4e5ae5e38ae5f649c92a0367632a`. The static screen uses the generated geometry and trig data in the existing calculator.

```sh
node instrumentation/fast-reset/t11_static.js --check
g++ -std=c++17 -O3 -fopenmp -ffp-contract=off -Ibuild/t11-static instrumentation/fast-reset/wall_delay_turn.cpp -o build/wall-delay-turn
(cd build/t11-static && ../wall-delay-turn --geometry)
(cd build/t11-static && OMP_NUM_THREADS=4 ../wall-delay-turn -3141)
```

The search uses all 65,536 stick pairs on sample 4094, grouped into 13,173 speed values. It assumes the same three neutral landings, rear walk, corner pins, full walking turns and camera −3141 for the C-up stick. The 429 distinct turn headings give 5,651,217 projected continuations. None gave the pair through the ground model’s stopping point, the speed cutoff or 4230. The calculator holds camera fixed and does not reproduce all prior movements for every projected combination. This was a way to select controls for continuous replay. It cannot eliminate all landing inputs. An earlier turn, different action or different departure position can still matter.

# Two ways to change the approach to 1008

**Mario can face −20470 just before touching wall 1008. He is sliding backwards.** The sign matters. On this run his velocity is (+286.873, +118.827), so he is going east. The [successful comparison before 1041](../even-1189/README.md#a-more-useful-target-before-1041) needs that facing with **positive** speed, much farther east. A second route obtains exactly +317.211304 on 3667 but misses the required position and facing.

The [JP tests](before1008.py) use the normal window warp after a prepared castle approach. All motion from entry uses controller inputs. No new A press occurs. Kieran supplied the opening recording and nim identified T11. These are bounded controller and calculator results. The box-star pickup remains open.

## How to obtain the facing

Follow the [flat lip jump kick](lip-timing.md) with inherited A through 3632. On the last two airborne updates use **(−90, 110) on 3633** and **(−46, 110) on 3634**. Center the stick for three updates. Press C-up with **(35, −78)** on 3638, release C-up and use (0, −120) on 3639. Center thereafter. The saved history is `lip-angle-1008-held`.

| Sample | What Mario does | Signed speed | Facing |
| --- | --- | ---: | ---: |
| 3624 | B + C-up starts the jump kick | −365.334 | −1098 |
| 3634 | Lands on 1790 | −356.609 | −1098 |
| 3638 | Walks on 1783 | −355.509 | −1040 |
| 3639 | Keeps the walking direction onto 778 | −354.509 | −1040 |
| 3663 | Turns on 1135 | +330.509 | +16554 |
| 3667 | Still heading east | +326.509 | +16554 |
| 3672 | Turns on 1208 | −321.509 | −27366 |
| 3677 | Turns on 1000 | +316.509 | +29780 |
| 3680 | Turns on 1157 | −313.509 | **−20470** |
| 3683 | Before 1008 at X −1267.745, Z −3649.878 | −310.509 | **−20470** |
| 3684 | Turns on 1008 | +309.509 | −28020 |

The late menu gave 150 attempts, 30 starting on each of 3680 through 3684. No test changed action or motion through 3688. The actual continuation turns on 1203, 1193 and 1186. With A up the initial B press produces a moving punch. Mario has stopped by 3667. Neither run reaches the rail pair or the box through 3710.

This demonstrates why the last two kick sticks matter. Changing the landing changes the position and camera when the next walking input is read. The search used the raw-stick lookup for a −1040 walk and checked the following deceleration update in JP. The retained facing survived several reflections before reaching the desired number. We have no way on this path to preserve the direction while reversing only the speed sign.

## How to obtain the speed

The target used here is X 1622.33544921875, Z −5041.17431640625 through −5040.7373046875, speed +317.2113037109375 and yaw −20470 on sample 3667. Distance means horizontal distance to this segment, ignoring height, action and floor. Even a distance of zero would still need a replay through the box and its own star.

Start from the [earlier charge](walk3605.md) on floor 982 through 3598. The controller history `before1008-early-549-held` changes the last three airborne sticks and then walks five times.

| Samples | Raw controls |
| --- | --- |
| 3599–3601 | (−18, −33), (82, −48), (−63, 27) |
| 3602–3604 | Center |
| 3605–3608 | (−114, −125), (−123, −111), (−119, −89), (−124, −76) |
| 3609 | C-up with (−128, −63) |
| 3610 | (0, −120) without C-up |
| 3611 onward | Center |

Mario leaves the rear on 3610 at −374.211304, yaw zero. He turns on 1136 at 3638. **1008 pushes first, then 1009 turns him** on 3654. He turns on 1200 at 3660. On 3667 he reaches X 502.414001, Z −6502.216797 at exactly +317.211304, facing +21564. That is 1,840.888 horizontal units from the comparison. Both A histories agree. Counting the last wall alone would wrongly label this a bypass of 1008.

The best exact-speed example actually turning on 1008 in the new early batch was row 667, still 2,050.036 units away. Row 122, which turns on 1007 after touching 1008, comes within 92.160 at +299.211304 on 3685. By then it has already turned on 1041 and is facing +14824.

## How much room is there to steer?

The timing checks replace two to four polls with each of the [30 movement choices](controller_transitions.py), then resume the original input by sample. Motion covers position, velocity, speed, facing, floor and ordered pushes.

* **4,200 JP trials.** Test the [ordinary even line](compareEven.md) at every start from 3601 to 3653 and the [wide escape](escape758.md) at 3605–3609, 3635–3638 and 3646–3653, separately for each A history. The last change of motion at speed magnitude and horizontal travel both ≥317.211304 was from 3607. On 3608 only the (7, 0) neutral alternative changed the motion. It stopped Mario. Every tested later start kept the same motion through 3667. No T11 pair or box event occurred through 3677 or earlier exit.
* **660 follow-up trials.** Try the [west approach](../skip-1008/README.md) on 3640, 3641, 3652 and 3653, and early row 549 on 3637, 3638 and 3652–3654 with both A histories. None changed motion through 3670. For held-A lip row 958, all 30 changes on 3638 altered motion. Those starting on 3639, 3667 and 3679 did not. Each run compares through the later of 3670 and four updates after the start.
* **150 further trials** test the exact yaw run as described above. These counts include controls with equivalent outcomes.

For the larger search, first generate actual held-A states in JP and then project ordinary deceleration with the [ground calculator](../../docs/wall-ground.js). Stop a projection on leaving the model or after 3718. Count the first 1008 push during ground movement separately from the wall that actually turns Mario.

| JP releases projected | Distinct starts | First 1008 visits | Exact positive speed on 3667 | Also touched 1008 by 3667 | Also turned there |
| --- | ---: | ---: | ---: | ---: | ---: |
| Prior one- to three-walk batches | 4,749 | 970 | 1,567 | 53 | 51 |
| Earlier 3582 release with one to nine walks | 1,648 | 629 | 423 | 379 | 229 |
| Kick landing and aimed walk | 961 | 246 | 0 | 0 | 0 |

The earlier release search measures individual air-stick costs, tests their combinations in JP and allows another 0.100006103515625 per extra walking poll compared with deceleration. It samples walking directions around the camera using a fixed seed. Of 1,648 results, 131 left the rear at nonzero yaw, but none of these 131 remained in the ground model through 3667. In JP, row 752 falls over floor 1653 on 3612 at −372.211304. Row 869 has stopped in first person by 3667.

All 1,599 projected first visits to 1008 in the first two batches approached at yaw +15514. The kick batch varied B versus B with C-up, the last kick stick and the aimed walk. Of 11,326 tested walking sticks, 983 retained the selected yaw with speed magnitude ≥340 on the following deceleration update. The 961 distinct releases yielded 165 positive-speed first visits with 157 distinct incoming yaws from +15599 to +16202. They arrived below +315.721 speed before contact. Another 81 came with negative speed and 56 distinct incoming yaws from −20518 to −20418. The closest was −20471. The separate follow-up above changed the penultimate kick input too and obtained the exact facing.

The screen groups releases by XYZ, speed, yaw and floor within each batch. Hidden state and later action changes are outside its coverage. JP checked selected projections, plus controls, on both A histories. Those 34 saved histories and both exact-angle inputs replayed from their serialized pads. No exact target or box star was found. The finite misses leave other movement techniques and timings open.

## Reproduction

Generate the [escape archives](escape758.md#reproduce) first. From the workspace root, run the following with the local Wafel interpreter.

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$script = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/before1008.py'
$movie = 'build/pss-tyler/into1044/fast44.m64'
foreach ($mode in 'menu','early','lip','verify','angle') {
    & $py -B $script $movie --mode $mode
    if ($LASTEXITCODE) { throw "Failed $mode" }
}
```

Outputs stay under `build/pss-tyler/before1008`. The original 3584 input checkpoint is used for `angle-new.json`. The other `new.json` archive starts after **3581** so it can preserve the earlier release. Its three extra controller samples must remain attached to each history. Use the script’s independent replay check for this archive.

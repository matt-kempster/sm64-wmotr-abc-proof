# A different last reflection before 1189

**Skipping 1038 can produce exactly the desired yaw, at the wrong place.** The best new finish starts one update before 1044. It collects the star with inherited A after supplying the initial motion. The controller approach to that start remains open.

nim identified T11 and Kieran made the reference recordings. The [JP checks](alternate1194.py) use the [two controller prefixes](road-west.md) from a prepared castle approach through the ordinary PSS warp and floor 982 charge, with inherited A and separately with A up. Neither history presses A in PSS. Samples identify completed updates.

## Changing one facing before 1204

On 6249 the unchanged controller reaches 1189 at sample 3690 with +297.557129 and yaw −5792. The assisted target at that point is X 1889.306641, Z −5819.151855, +312.692230 and yaw −14033. The two tests below each supply **one facing** earlier, leave the speed unchanged and use neutral inputs thereafter.

| Sample and supplied yaw | Subsequent turns | Sample | X, Z | Speed, yaw | Distance from target |
| --- | --- | ---: | --- | --- | ---: |
| 3652, −12371 | 1007 → 1200 → 1190 → 1037 → 1190 | 3674 | 1839.434, −5903.637 | +313.557129, −10835 | 98.107 |
| 3653, −12615 | 1014 → 1200 → 1190 → 1042 → 1189 | 3675 | 1877.296, −5839.499 | +312.557129, −10591 | 23.628 |
| Same 3653 trial continued | 1042 → 1190 | 3681 | 1737.033, −6077.108 | +306.557129, −14033 | 299.548 |

The extra turn pair costs six speed units. Its yaw works because the 1042 and 1189 wall normals have yaws +23664 and −10825. Two reflections change the facing by 2 × (−10825 − 23664), or **−3442** modulo 65536. The last three positive outer-wall departures in the second trial give −7149, −10591 and −14033. At 3678 Mario even leaves 1042 at yaw −7617, the heading required before 1189. His position then is X 1201.579, Z −5443.231. He reaches 1190 too far toward negative Z, then runs into 1035 on 3685.

The [static screen](alternate1194.cpp) varies one facing through all 65,536 values on each of samples 3649–3654 of 6249. Follow the deceleration model through a drop, unsupported step or last update starting at speed magnitude ≥301. Count positive departures on 1189 or 1190 with VX < 0 and VZ > 0. Among 393,216 trials there is one such departure at exactly −14033. The fastest with yaw error <1024 has +307.557129. None gives a T11 pair. Among departures at least +312.692230 within 100 units of the target, the best facing error is 3198, the first JP comparison above. These are finite trials of supplied facings.

## Using 1041 instead

The second screen uses supplied points on the radius-50 offset lines, including near the ends of the corresponding walls. These are geometric starting points. No preceding reflection is assumed to have reached them. At −315.692230 and yaw −7617 try three updates ending in a turn on 1189 or 1190. Compare to the 6249 exit.

* **1042** gives 36,322 such returns in 51,969 trials. The closest misses by 85.145. Sample Z from −5678 to −5272 every 1/128.
* **1041** gives 81,921 returns from 81,921 starts with Z from −5196 to −5156 every 1/2048. The closest misses by 0.000244. Of 9,206 returns within 2.2 units, 22 produce the airborne pair with corrected X ≥919 four updates later.

For a longer approach, target the nearby [7649 departure](road-west.md) at yaw −14064. From the 1044 offset line try Z from −4450 to −4350 every 1/2048, speed −321.895996 and yaw −11678. From X 1700 one update earlier, try Z from −4330 to −4250 at the same spacing with speed +322.895996 and yaw −19890. Require turns on 1186, 1041 or 1045, and 1189 or 1190 spaced three updates apart. The earlier search also requires 1044 or 1049 on its first update. Of 204,801 and 163,841 starts respectively, 700 and 702 pass the same 2.2-unit and airborne-pair checks. These counts do not test pickup.

## JP pickup from before 1044

Follow 7649 to 3680. Supply X 1700, Y −2133.191406, Z −4294.915527, floor 1518 and its height, speed **+322.895996**, yaw **−19890**. Retain the action, camera and stored slide variables. From here use controller inputs only.

| Sample | Turn or contact | Speed | Yaw |
| ---: | --- | ---: | ---: |
| 3681 | 1044 | −321.895996 | −11678 |
| 3684 | 1186 | +318.895996 | −20438 |
| 3687 | 1041 | −315.895996 | −7586 |
| 3690 | 1189 | +312.895996 | −14064 |
| 3694 | 903 → 1034 | +308.895996 | −14064 |

Center through 3694. The original 7649 finish lands on 1033 but now gives intended yaw −1928 and +286.929352 on the first slide update. The recorded 58 replacement sticks aim for the original intended directions under the changed camera. They give intended yaw −21245 and **+305.050323** on 3697. With inherited A, Z on 3753 and neutral thereafter, the box breaks at 3755, its child star appears at 3764 and Mario uses that child in action 0x1904 at 3867. With A up both finishes land and leave the box intact.

## Why the ordinary approach cannot feed this exact start

The [reverse check](alternate1194-prior.py) uses the [prior 1630 method](../exit-1186/prior1630.py) and the [local ground and rounding assumptions](../before-1190/reverse.py). It treats the supplied point as the end of an update, before the next pre-movement checks. Require two ordinary completed ground updates of first-person deceleration, each losing one speed unit, with no steering or extra displacement. Allow wall queries at both radii, including simultaneous contacts.

Reversing eight quarters from the JP start puts Mario on **rail 1181**, X 2305.1208–2305.1365 and Z −4082.5842 to −4082.5684. Traveling forward, the first quarter would drop from Y −2000.558350 onto floor 1517 at −2106.527832. The **105.969482** drop exceeds 100 and forces Mario airborne. The only alternative last contacts retained by the wall screen are simultaneous 1185 and 1186 pushes six or seven quarters before the target. Both require a base height below the possible preceding floor. The check also excludes a pre-movement push onto the rail at the required coordinates.

All 702 screened X = 1700 candidates lie within Z [−4295.25, −4286.25]. At the same +322.895996 speed and yaw −19890, the entire interval forces at least **104.897949** of drop. This conditional calculation excludes the last two uninterrupted ground updates into those starts. It leaves a different approach to 1044, an air or action transition and other positions open. The 3653 alternative gives the correct heading after 1042 but has no demonstrated connection to this region. The [follow-up proofs and replays](rail1181.md) check this interval in Rocq and test landing at the working position. Even matching the speed and facing by landing there leads to a butt slide.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace root.

```powershell
& $python -B "$pss/instrumentation/bypass-1192/alternate1194.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/alternate1194-prior.py"
```

In Ubuntu-24.04 use the existing local surfaces dump.

```bash
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
mkdir -p build/pss-tyler/alternate1194
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/alternate1194.cpp" -o build/pss-tyler/alternate1194/search
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=2 ../alternate1194/search
```

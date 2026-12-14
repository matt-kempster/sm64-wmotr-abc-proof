# The even-yaw approach to 1189

**All 255 prepared positions can finish with A inherited.** This extends the [original launch check](../incoming-1189/README.md#getting-the-right-direction-from-1041) through use of the box’s own star. Getting the right motion from floor 982 remains open. nim identified T11 and Kieran developed the reference movies.

## How close can the controller get?

**The controller gives the exact speed. The approach direction is wrong.** Use [turn](../incoming-1189/inputs.csv) from the −401.120728 east charge, changing only the sticks at 3602 to (−75, −74) and 3603 to (+11, −98). Keep C-up at 3607 and go neutral after 3608 as before. The [JP verifier](verify.py) checks the ordinary PSS opening and each input for no new A press. [Observed states](observations.csv) match with A up and inherited. The target box stays intact through 3720.

| Completed sample | Last turn or location | Signed speed | Facing |
| --- | --- | ---: | ---: |
| 3608 | Rear departure | −376.211304 | 0 |
| 3614 | Chute mouth | −370.211304 | 0 |
| 3637 | 1135 | +347.211304 | 15514 |
| 3652 | 1008 | −332.211304 | 1532 |
| 3658 | 1199 | +326.211304 | 21564 |
| 3665 | 1194 | −319.211304 | −24158 |
| 3670 | (1811.275391, −2262.014404, −5658.002930) | **−314.211304** | **−24158** |
| 3672 | 1187 | +312.211304 | −4196 |

At 3670 the nearest saved X/Z pair is (1812, −5657.142578), **1.124839 horizontal units** away. The velocity is (+230.863, +213.145) in X/Z. The working heading at that speed gives (+208.499, −235.068). Changing facing by 16604 yaw units (91.21°) to −7554 **alone** hits 1189 but clips 1038 before launch.

**Diagnostic at the actual X and speed.** Supply −7554 and increase Z by exactly 1. Mario launches at +309.211304 and uses the box star at launch +173 with A inherited. The test keeps the controller Y, floor and camera. Of all 6,145 offsets from 0 to +3 in steps of 1/2048, exactly 1,247 consecutive values from +0.90771484375 through +1.51611328125 produce the launch and complete the [turn finish](../incoming-1189/finishes.csv). The reverse check below rules out that entire small interval for the specified straight approach from an outward wall reflection. This artificial adjustment is a diagnostic, not a legal input.

**Stick test.** Keeping the earlier flight fixed, hold C-up and vary every raw stick on 3607 with A inherited. At 3608, 65,311 of 65,536 give −376.211304 at yaw zero. They form 233 groups by action, XYZ, velocity, signed speed, facing and floor. With the first representative of each group, 74 have −314.211304 at −24158 on 3670, 48 have that speed at 8602 and 111 have stopped. None gets the pair by 3675. This grouping does not assume every hidden field agrees.

## What works after the approach

[finishes.py](finishes.py) goes through the ordinary window entry and floor 982 buildup to the rear checkpoint at sample 3614. For a diagnostic trial it then supplies XYZ, supporting floor and height, signed speed −314.2113037109375 and facing −7554, retaining the camera and action history. The [510 rows](finishes.csv) list the stored positions for both A histories. Each preparation is followed by five neutral updates and the same fixed finish inputs. The first 58 sticks of the earlier matched finish were adjusted for this camera.

| Event | A held before entry | A up throughout |
| --- | --- | --- |
| One update after placement | 1189 at +313.211304, yaw −14096 | Same |
| Four updates later | 903 then 1034 at +309.211304 | Same |
| Launch +2 | Land on 1033 | Same |
| Launch +38 → +39 | Vertical velocity +37.5 → +33.5 | +37.5 → +9.375 |
| Launch +61, +70, +173 | Break the box, see its child, use that child in action 0x1904 | Box remains intact through +173 |

The held-A trials give 255 pickups in 255 preparations with no new A press. All 255 A-up trials land. The missed finishes apply to this continuation only.

## Are the integer X coordinates good targets?

A controller approach has to arrive somewhere the game can actually put Mario. The [reverse calculation](reverse.py) tests the particular X/Z pairs in the CSV. It checks 606 static wall candidates, requiring the last reflection to send Mario outward from X ≥ 620 at a plane distance of 49–51, with upper wall query height from −2500 to −1700 and nine units of slack along the projected wall span. Assume a straight deceleration exit at yaw −7554 with unit losses, floor normal Y from 0.97 to 1 and at most one unit of displacement error per axis. Only the 1041/1045 plane two updates earlier survives, and only for integer X from 1759 through 1776.

For the tighter check, require an ordinary departure within 0.01 of plane distance 50, followed by eight ground quarter steps without corrections. Each quarter starts on a projected static floor of the given grade whose vertex height range overlaps [−3000, −1400]. Reverse both rounded binary32 additions using the stored normals and test floor membership. **None of the 255 points fits.** The closest is X = 1769, Z = −5631.623535. Its implied departure at (1355.809204, −5165.780762) misses the plane-distance target by 0.079213. This is a distance residual at the earlier wall, not a tolerance on T11 itself.

As positive controls, the [upper preparation](../incoming-1189/observations.csv) at (1769.071899, −5631.665527) and the [1041 preparation](../feed-1041/observations.csv) at (1769.071655, −5631.665527) both reverse to their recorded departures. The residuals are 0.000214 and 0.000024. Thus the nearby fractional coordinates matter. Intervening pushes, different departure mechanisms, altered speed or other actions can fall outside these tests.

## Prepared position checks

These are JP replay and local geometry checks outside the Rocq theorem. From the workspace root, use the [replay guide](../../docs/guide.md) variables and the [local surface dump](../late-1042/search/README.md).

```powershell
& $python -B "$pss/instrumentation/even-1189/finishes.py" $movie
python -B "$pss/instrumentation/even-1189/reverse.py" build/pss-tyler/corner-study/surfaces
```

## A more useful target before 1041

[strip.py](strip.py) takes the [controller approach](../feed-1041/README.md) at 3694. Fix X = 1622.335449, Y = −2234.055420, the reached floor, action and camera, supply +317.211304 and yaw −20470, and vary only Z over all 4,096 binary32 values in (−5042, −5040]. Exactly **896 consecutive Z values** from −5041.17431640625 through −5040.7373046875 give 1041 → 1189 → T11 and the pickup with inherited A.

At the actual controller Z = −5040.822754 this needs just the motion change from +288.129761 and yaw −9467. Mario leaves 1041 at −316.211304, yaw −7554. Two updates later he has **−314.211304 at X = 1769.071655, Z = −5631.665527**. His next update hits 1189. He launches four updates later at +309.211304, lands at +2 and collects at +172. The endpoints of the successful strip give incoming (1768.994629, −5631.999023) and (1769.090454, −5631.584473). The coordinates vary together. The tests do not describe a rectangular tolerance.

**Where the exact-speed controller line must change.** With unit losses the target before 1041 would be due at 3667. At 3658 on 1199 the minimum chord to this entire Z range is 2973.430 units. Nine movements provide at most 2890.902 if there is no extra displacement. Mario is already **82.528 units short**. Even from 1008 at 3652, assume the six [road crossings](../feed-1041/distance.py) in order, no extra travel and seven final unpushed quarters at −20470 on grade Y ≥ 0.98. Allow one unit of error per axis in those quarters. They start at X ≥ 2124 and Z ≥ −4834. Reaching that area needs at least 4408.000 units, with 4307.300 available. The shortfall is **100.701** under those assumptions. This compares two different runs at the same target, without joining their states.

**What feeds the recorded upper turn?** The separate [prior.py](prior.py) calculation uses the upper example at X = 1769.071899. Under its corridor, outward turn, ordinary travel and clearance assumptions the 1041 departure traces back three updates to 1185/1186 or 1187/1188. With the narrower floor and single-quarter correction assumptions the latter plane misses the required Z by over 0.55. The former admits X from 2201.4317 to 2201.4524, Z from −4798.0491 to −4798.0199 at +319.211304 and yaw −20470. Another ordinary turn before that must be on 1044/1049 at −322.211304 and yaw −11646. This is a conditional screen for the recorded exit, not all 896 successful Z values.

## The faster return and wall 1650

The `faster` JP replay changes only samples 3602 and 3603 of [direct](../feed-1041/inputs.csv) to (−41, −88) and (−74, −105). It gains one unit over the exact-speed line at 3652. With −333.211304, Mario touches 1008 three times but the **last** push is 1007, giving yaw 9468. On 3671 he has positive +314.211304 at yaw 14494 elsewhere on the road.

Two more controller comparisons change samples 3599–3603. On `edge`, X = −5972.944336 at the rear turn and the last push at 3652 is again 1007. On `blocked`, X = −5975.638672 with the same speed, heading and Z at 3607. The next movement hits **1650** twice, stops at Z = 6139 and loses all forward speed.

The extra speed would buy one more movement. Two checks explain the difficulty.

1. [exit.cpp](exit.cpp) starts **after** a hypothetical flat rear departure with yaw zero, speed −377.211304, Y = −4587 and Z = 6097.7890625. Across all 4,829,185 binary32 X values from −7536 to −5178, the static movement model gives a 1008 reflection at −333.211304 after 44 updates **only for X from −5997 through −5973**. 1009 has separate intervals that do not lead to the desired approach in the scan.
2. [verify.py](verify.py) goes back **before** departure on the `edge` JP replay. Supply just X at 3607 for each of those 49,153 values. With the same 3608 input, every test hits 1650 twice and stops. The model’s hypothetical rear exit is missing at all of them.

This rules out combining the tested rear departure with that particular modelled 1008 turn. Longer schedules, different starting heights or angles, other movement actions and paths omitting 1008 are separate questions.

## Wider search

[scan.cpp](scan.cpp) first matches the new controller trace from 3608 through 3670 on position, floor, speed and facing. It then runs two diagnostic searches with the [static movement model](../late-1042/search/README.md). The [counts](counts.csv) record outcomes for each setup.

| Changed field | Starts | Still in the model at target time | At −314.211304 and yaw −7554 | Paired launch within the next five movements from negative target speed |
| --- | ---: | ---: | ---: | ---: |
| Flat rear X and speed, facing zero | 53,121,035 | 11,566,944 | 0 | 0 |
| One arbitrary facing on the controller line | 4,128,768 | 3,181,333 | 8 | 0 |

The first test uses the same X range as above, and eleven starting magnitudes 372.211304 through 382.211304 at integer intervals. This fixes the fractional part of the requested speed under unit losses. Z is the result of four rounded flat quarters from 6475. These are hypothetical starting states. The second test tries all 65,536 facings once after each completed sample 3608–3670, then continues to 3670. Of its eight exact speed and yaw matches, only the edit at 3670 itself lands in the broad X/Z rectangle [1685, 1941] × [−5734, −5581]. That edit misses in JP.

Rows count trials, including repeated states. `via_1041_or_1045` counts a reflection on either wall for a path surviving in the model. `negative` filters to the requested signed speed, `yaw` also tests −7554, `rectangle` filters negative arrivals by X/Z and `aligned` adds yaw. `next_1189` and the two pair columns use the negative arrivals. The nearest example is measured against the upper noninteger point regardless of facing. The last four columns give the highest negative exit magnitude at 1008 and 1009 during the prefix and its starting parameter, or zero if absent. Parameters are X × 2048 for room tests and signed yaw for facing tests.

The model omits general action changes, ceilings and dynamic objects. The diagnostics are finite calculations, not a Rocq proof of impossibility. The next useful search is a different turn **before 1008** feeding the fractional 1041 approach. A successful input sequence still needs to preserve the appropriate camera and held-A history through collection.

## Reproduce the controller and transfer checks

Use the same variables as above from the workspace root. The optional export contains the 63 controller checkpoints for the static search.

```powershell
$study = "$pss/instrumentation/even-1189"
& $python -B "$study/verify.py" $movie --sticks --offsets --wall --export build/pss-tyler/corner-study/even-in
& $python -B "$study/strip.py" $movie
& $python -B "$study/prior.py"
```

Use Ubuntu-24.04 from the workspace root with the same local surface dump. Compare the scan to the checked CSV. All generated inputs and binaries stay local.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/even-1189
out=build/pss-tyler/corner-study
for prog in scan exit; do
  g++ -std=c++17 -O3 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include "$study/$prog.cpp" -o "$out/even-$prog"
done
(cd "$out" && OMP_NUM_THREADS=8 ./even-scan < even-in > even-counts.csv && OMP_NUM_THREADS=8 ./even-exit)
diff --strip-trailing-cr "$study/counts.csv" "$out/even-counts.csv"
```

# Which last turn could feed Rory’s guardrail pin?

**Under the bounds below, one ordinary grounded turn cannot put Mario at either of the two new braking starts.** The calculator does find the exact motion needed for the last part. Mario needs to be inside the road, already braking west and downhill, before 894 and 1050 push him together. Allowing those same walls to turn him at the end of the previous movement changes which wall test ends the next movement.

[Guardrail overview](rory-pin.md) · [Earlier 1050 approach](before1050.md) · [Rocq proof](../proofs/PinLastWall.v) · [Calculator](../instrumentation/fast-reset/pin_release_match.cpp)

## Two positions worth aiming for

Rory Coughlan’s original movie and the alternate +288 start have [recorded box-star pickups](rory-pin.md#lower-braking-entry). I used their last state before B as a target. The new starts below are **supplied** for the calculation. Both are on 1220 at Y −1942.206299 and Z −2782. Facing stays fixed. West means decreasing X and downhill means decreasing Z.

| Target | Starting X | Starting speed | Yaw | Braking updates | Final X, Z on 1541 | Speed before B |
|---|---:|---:|---:|---:|---|---:|
| Rory at 154 | 1464 | +315.107086181640625 | −24075 | 1 | 1479.980835, −2786.184814 | +315.2332763671875 |
| Alternate at 151 | 1460 | +301.6285400390625 | −24368 | 43 | 1479.979858, −2786.167725 | +307.054718017578125 |

Final Y is −1942.605347 in both. The [calculator](../instrumentation/fast-reset/pin_release_match.cpp) checks equality of all three coordinates, speed, yaw and floor against its own runs from the documented starts, before rounding for display. Rocq's `joins` checks the binary32 outputs, the fixed heading lookup, the projected wall tests in order, both floor triangles, their heights and the drop check. It uses the two local walls and the two local floors. It assumes uninterrupted braking, the stated input motion, the absence of interfering surfaces and the usual probe order. The calculator separately uses the full static collision mesh. Neither check equates camera, input history, action timers or objects. There was no emulator test in this study. A controller-only pickup remains open.

The single-update example shows why the last quarter matters. The two walls both see the same proposed point in each pass. The order is 894 then 1050.

| Quarter | Proposed X, Z | Radius that catches both | X, Z after the pushes |
|---:|---|---:|---|
| 1 | 1405.976196, −2834.751953 | 50 | 1505.855225, −2760.573486 |
| 2 | 1447.831421, −2813.325439 | 24 | 1479.980225, −2786.184570 |
| 3 | 1421.956421, −2838.936523 | 50 | 1505.831787, −2760.481689 |
| 4 | 1447.807983, −2813.233643 | 24 | 1479.980835, −2786.184814 |

The lower test misses on quarter one. The upper pair then shoves Mario far enough inside to keep the road. The final lower pair leaves no upper hit. Moving the first upper pair to the preceding movement can put an upper hit on quarter four instead. In braking, a non-glancing final hit calls `slide_bonk`. The familiar sign-changing reflection belongs to first-person deceleration. A switch from that action into braking is an extra assumption in the favorable exit tests. See the [paired comparison](../instrumentation/fast-reset/pin_side_cases.md#why-a-working-first-braking-quarter-need-not-work-as-a-final-turn).

## What is left of the wall search?

Rocq checks the 606 static wall triangles in **each** generated JP and US mesh, a support test over 1,126 triangles, and the sine and cosine tables. It does not sample a few incoming angles and extrapolate. The direct approach in `PinLastWall` has these hypotheses.

* The upper contact has a projected point at Y −1965 through −1600. Its exit follows the wall normal by 50 units with at most three units of residual displacement on each horizontal axis. The proof also accepts any exit in the resulting larger bounds. A simultaneous large displacement by another wall may leave them.
* At the exit there is support on an upward-facing static triangle above −8191 and at or below −1450, with X and Z truncated as on this part of the road. This is weaker than requiring the game to pick that particular floor.
* Mario then travels at positive speed and fixed yaw −25280 through −24000 inclusive. This includes all three positive braking headings compared here. Displacement is an arbitrary nonnegative distance scale times the table direction, plus **at most four units total per axis** through the end of the segment. The proof lets speed vary. It does not grant a second turn or unlimited sideways correction.

The tested destinations are the local road rectangle X 1456…1506, Z −2809…−2777, the braking starts X 1966…1999, Z −2316…−2314, and the horizontal location of the prepared freefall X 2199…2200, Z −2096…−2095. The freefall comparison only concerns a straight ground approach to those coordinates. A fourth test allows travel of at least 68 along the direction to a first paired query at X 1405…1456.1, Z −2861…−2809.9.

Only **893, 894, 1048 and 1050** survive the initial bounds. None can feed the documented starts or the part of the local rectangle with Z ≥ −2801, including both new positions. The earlier [isolated 894 exit](before1050.md#the-exact-edge-turn) was at (1456, −2760). The single-update start needs eight more units east and 22 downhill. The 43-update start needs four east and 22 downhill.

In the remaining eight units of Z, `grid_limit` requires **1048 or 1050** and less than 11 units of travel scale. A single high-speed quarter in the 68…80 range is already too far. For an immediate side hit with the proposal at Z ≤ −2810, the side normal points slightly downhill. Even the lowest qualifying start at Z −2809 needs at least one unit extra uphill from the proposal after accounting for that push. Additional contacts need their own analysis.

| Collision | What goes wrong |
|---|---|
| 893 or 894, end of rail | For the relevant exits X 1444…1459, Z −2763…−2757, the next quarter proposes X below 1416. With scale 68…80, ±0.25 arithmetic allowance and a lower correction to Z −2786, no live floor is available even with ±40 more X and −20…+80 Z. |
| 1048 or 1050, side of rail | The ordinary incoming yaw must be −8646…−7366 with negative speed, moving east and downhill. To reach the raw proposal X 1398…1507, Z −2862…−2810 from support two quarters earlier at total scale 136…160, the extra displacement on at least one axis must exceed 35 in magnitude. This test includes proposals for a paired push. |
| East post 1663 | A supplied exit at X 2275, Z −1769, +321.5 and yaw −25760 can hold. Its predecessor is at X 2324.783, Z −1807.595 over the death plane. For outgoing yaw −28000…−23008 with the ordinary turn and negative incoming speed, a grounded predecessor at Z > −2810 and scale ≥68 needs over 28 extra units east to reach X ≥2275. The hold by itself supplies no pickup. |
| Hypothetical east rail at X 2275 | From X 2225, +295.799988 and yaw −24075, 819 sampled Z values duplicate Rory's six fields after 154 brakes. Rocq finds **no static wall** in the entire box X 2173…2327, Y −1866…−1760, Z −2169…−2038. It covers the gap between samples as well. |

The [east survey](../instrumentation/fast-reset/pin_inverse_wall.md) and [side survey](../instrumentation/fast-reset/pin_side_cases.md) give the independent calculator tests. In particular, 511,566 supplied side turns retained the strip initially and selected 1584 on the first braking quarter. Of 1,705,860 paired turns, none passed the first braking update. An upper collision on quarter four stopped 1,172,602 of them.

## Testing exact speed rather than a fast hold

For binary32 positive speed in [280,317], `increment` proves that the strip brake adds exactly **4135/32768** per update, including both rounding operations. For a target speed and a chosen number of braking updates, that fixes the starting speed. The calculator enumerates every positive count back to +280 for each of ten successful pre-B speeds. These come from Rory’s holds 153…157 and 162, the +295.7 and +295.6512146 variations, and the +290 and +288 lines. Counts are relative to the supplied starts. The ten targets give 2,691 speed and duration combinations in total, counting separate releases separately.

| Supplied exits or queries | Trials | Exact six-field matches |
|---|---:|---:|
| East side 1661/1662, X 2225, Z −1719…−1668 by quarters | 551,655 | 0 |
| East end 1663 including extra side displacement, X 2225…2275 by quarters, Z −1769 | 540,891 | 0 |
| End of rail at Z −2760, sole supported test at X 1456 | 2,691 | 0 |
| Side turns without paired contact | 535,509 | 0 |
| Side turns with paired contact | 7,276,464 | 0 |
| Artificial displacements over the whole-unit square X 1456…1506, Z −2810…−2760 | 6,999,291 | 1,035,807 |

The first five rows total **8,907,210**. Side proposals use X 1405.5…1506.5 and Z −2810…−2860 at half-unit spacing, body Y −1941.7073975, both probes, and require a supported exit. Several proposals can give the same exit. Counts describe tests, not distinct input histories. Only the speeds for each uninterrupted brake duration are exhaustive. Positions are sampled.

All displaced matches lie between Z −2809 and −2782. Of them, 747,445 are inside the part ruled out even at zero travel scale. The remaining 288,362 require the short side approach described above. The two starts at the top are nearest on that displaced grid for their respective reference releases. There is no claim that these are the closest continuous solutions.

### Why the observed +296.886 approach cannot simply wait longer

The speed test is independent of where a collision occurs. Measure speed in units of 1/32768. Each one-unit loss costs 32,768 of those units and each positive brake adds 4,135. For an exact match, the difference between the initial and target numbers has to equal `32768 × losses − 4135 × brakes`. Multiplying by 1047 modulo 4135 recovers the required loss count modulo 4135.

`linked` computes the ten target speeds with CompCert's operations. `budget` proves the following necessary counts, even allowing the loss and brake steps to alternate in any order. Every brake must start at positive speed in [280,317]. The table uses magnitudes and allows sign changes that preserve magnitude.

| Starting magnitude | Source | Minimum losses required | Minimum braking updates required |
|---:|---|---:|---:|
| 296.885925 | [1188 return](before1050.md) | 98 | 921 |
| 296.877167 | Closer 1188 return | 1,464 | 11,746 |
| 302.343475 | Backward exit from 890 | 1,314 | 10,514 |
| 294.689056 | [1186 return](../instrumentation/fast-reset/pin_backward_inputs.md) | 411 | 3,419 |
| 304.923676 | Supplied shifted 894 comparison | 990 | 7,926 |

In particular, an approach that spends all the losses first would fall below +280 before it could use the assumed braking rule. The counts are lower bounds on reproducing **these exact numbers**. They are not required to collect a star at a slightly different speed. For example, +296.885925 with eight losses and 208 braking updates misses one of the reference speeds by only 6/32768. A different speed-changing action also leaves the model.

## Where to look next

I would work backward from **the first quarter of braking**. That is when the first upper pair needs to happen. On the +301.628540 line the first proposal at X 1405.872437, Z −2834.010742 misses the lower end test by about 0.011. Both walls catch the upper test. The next three quarters end lower, upper, lower. That suggests looking for an earlier landing or a second displacement which keeps the right heading and gets a brake running before contact. Arriving near the position in first-person deceleration alone leaves the action problem. The [prepared freefall](rory-pin.md#skip-braking-by-landing-directly) is a separate way to skip braking.

## Reproduce

From the PSS proof directory, with the existing static geometry in the workspace, use Ubuntu-24.04 for the calculator.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_release_match.cpp -o build/pin_release_match
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_release_match")
```

Use Ubuntu for the proof pipeline.

```bash
bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/PinLastWall.vo
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinLastWall pin_last_wall_checked
```

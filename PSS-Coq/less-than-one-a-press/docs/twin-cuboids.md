# The two T11 resets, one movement at a time

**There is a small region that gives both resets in the calculator. Inside it, 50 thin columns bring Mario back to the precise movement used in the recorded finish.** We do not yet have a path into them from normal PSS entry. The [existing pickup](timer-routes.md) starts with a supplied airborne state. The [JP replay follow-up](twin-replay.md) checks the controller arrival and shows that the precise movement is optional for collecting the star. The [larger JP check](twin-replay.md#six-slices-through-the-entry-cuboid) got a pickup at every X/Z pair on six supplied slices, including 239,714 starts with a different movement on +3. See also the [separate waiting-star flights](t11-return.md).

Credit goes to nim for T11 and Kieran for the original files and opening inputs. BBMaths suggested using a volume around the pickup. Here we apply that idea earlier, to each movement near the railing.

[Inspect a position](t11-cuboids.html) · [Other cuboids](t11-cuboids.html#other) · [All seven checkpoints](../instrumentation/fast-reset/t11-cuboids.csv) · [The 50 columns](../instrumentation/fast-reset/t11-columns.csv) · [Matched pairs at each stage](../instrumentation/fast-reset/t11-links.csv) · [Quarter-steps](../instrumentation/fast-reset/t11-quarters.csv)

## Which target should I aim at?

Use the **50 columns** to reproduce the reference movement under the stated camera conditions. Pick one row and keep its X and Z together. For example, the original X is 1596.4561767578125 and the original Z is −5740.78564453125. Increase X by one binary32 step (1/8192), leaving Z unchanged, and Mario still relaunches twice but misses the exact continuation. Increase X by two steps and the continuation matches again. The point one step away still collected in the JP tests.

Use the **larger box** to look for different finishes. It gives both resets under the conditions below. A different line leaving the second reset still needs its own pickup check. Nothing here proves these particular boxes are necessary for every T11 route.

| Field at the start of the two neutral movements | Inclusive range or required value |
| --- | --- |
| X | 1596.4561767578125 to 1596.480224609375 |
| Y | −2274.525390625 to −2269.000244140625 |
| Z | −5740.8837890625 to −5740.78564453125 |
| Forward speed | Either +310.3404541015625 or +310.340484619140625 |
| Facing | Any integer from −14224 to −14209 |
| Stored slide yaw | **−14225 or −14216**, two discrete values |
| Vertical speed | −48 |
| Action | Airborne butt slide at timer 12 with the bounce unused |
| Floor under the position | 1508, still above the road |
| A | Already held. No new A press anywhere in this continuation. |

The two speeds are adjacent binary32 numbers. Each comes with its own horizontal velocity and stored vector in the full table. Both movements with neutral stick use the same sine and cosine bin for all 16 facings. At the start, facing −14224 is fine. Storing −14224 as the earlier slide angle is a [different question](incoming1510.md).

There are 198 X values, 202 Z values and 22,632 Y values. The product is **905,189,472 binary32 positions** within roughly 0.024 × 5.525 × 0.098 game units. Most need not be reachable. The 50 X/Z pairs give 1,131,600 positions when combined with the same height interval. Neither number is a probability.

## What the boxes mean

Each row is an instant just after a movement, except for the first row which starts the calculation. Update 0 is the first takeoff. Values in this table are rounded. Use the full-precision table for comparisons. Where two speeds are listed, keep the lower or reference row through reset 1. A single value for Y is a flat box, usually because the landing snaps Mario to that height.

| Update | Action and floor | X | Y | Z | Speed |
| --- | --- | --- | --- | --- | --- |
| −3 | Incoming air, 1508 below | 1596.45618–1596.48022 | −2274.52539 to −2269.00024 | −5740.88379 to −5740.78564 | +310.34045 or +310.34048 |
| −2 | Air, 1506 below | 1294.06750–1294.09155 | −2322.52539 to −2317.00024 | −5677.35254 to −5677.25439 | +308.99045 or +308.99048 |
| −1 | Fresh landing on 1510 | 993.00012–993.02417 | −2369.00024 | −5614.09863 to −5614.00049 | +307.64044 or +307.64047 |
| 0 | Reset 1, 1653 below | 919.00024–919.09546 | −2369.00024 | −5597.66211 to −5597.58789 | +306.16776 |
| +1 | Air, 1504 below | 764.24646–764.35120 | −2369.00024 | −5795.86523 to −5795.80811 | +303.53116 |
| +2 | Fresh landing on 1033 | 691.14563–691.25037 | −2347.31445 | −5777.91162 to −5777.85449 | +301.09320 |
| +3 | Reset 2, 1653 below | 409.85156–409.95630 | −2401.80835 | −5707.01270 to −5706.95557 | +302.04654 |

## What happens at the rail?

On the first ground quarter Mario hits 903 and 1034 in one wall query and leaves the road. Floor 1653 is the death plane far below. On the next poll the upper body check can push Mario along the rail. The reference uses 1034, then 1038 and 1034 during the air movement. These corrections make several distinct approaches converge. At +2 the first air quarter lands on 1033. The next ground movement leaves the road on its fourth quarter, setting the airborne timer back to zero again. The stored slide components at each launch have already been capped, while the movement speed is still over 300.

### Inputs and motion

| State | Facing | Stored yaw | Vertical speed | Timer | Stick for the next movement | Camera yaw used for that input |
| --- | --- | --- | --- | --- | --- | --- |
| −3 | −14224 to −14209 | −14225 or −14216 | −48 | 12 | (0, 0) | Neutral |
| −2 | Same | Same | −52 | 13 | (0, 0) | Neutral |
| −1 | Same | Same | −56 | 0 | (9, 60) | 13234 |
| 0 | −14480 | −14480 | 0 | 0 | (−18, −101) | 13963 |
| +1 | −14216 | −14480 | −4 | 1 | (−27, −100) | 12927 to 12942, inferred |
| +2 | −13863 | −14480 | −8 | 0 | (−81, 83) | 12994 |
| +3 | −13810 | −13810 | 0 | 0 | Start the remaining finish | 14018 on the recorded line |

The [archived measurements](../instrumentation/fast-reset/finish_targets.csv) skip +1. With the earlier motion fixed, the calculator tried all 4,096 input direction bins. Only the bin starting at 24848 reproduced +2. With the recorded stick that corresponds to camera yaw 12927–12942. That gives a requirement on the input direction. Reproducing the camera on every line is still open. A different camera can require a different raw stick.

Every column in the smaller set converges at +1 to X 764.3099365234375, Y −2369.000244140625, Z −5795.8310546875, speed +303.531158447265625, facing −14216 and stored yaw −14480. All match the archived +2 and +3 movement fields. The calculator does not claim identical camera history, other game state or star collection for those alternatives. The prior supplied example has its own full pickup evidence.

## Can I enter at a later cuboid?

Yes, conditionally. If an earlier action puts Mario directly into a later row, use that row's full movement state and the remaining inputs. The [link table](../instrumentation/fast-reset/t11-links.csv) keeps X and Z paired and tells you which pair to follow at the next stage. These numbers count positions in the calculator, with Y handled by the interval above.

| Update | X/Z pairs in the full box | Match the reference movement by the end | Also produced by the 50 starting columns |
| --- | ---: | ---: | ---: |
| −3, incoming air | 39,996 | 50 | 50 |
| −2, after one neutral movement | 39,996 | 50 | 50 |
| −1, fresh landing on 1510 | 79,790 | 97 | 50 |
| 0, first takeoff | 238,833 | 170 | 43 |
| +1, across the rail | 202,606 | 1 | 1 |
| +2, fresh landing on 1033 | 202,606 | 1 | 1 |
| +3, second takeoff | 405,094 | 1 | 1 |

The first 50 columns give 50 distinct landings, then 43 takeoff positions. A single airborne movement makes them coincide. The 47 additional matches on 1510 and 127 additional matches at the first takeoff make useful independent targets. They cannot be attributed to the original 50. At +3 a match means equality with the comparison point itself. Points in that last enclosing box are not all outputs of earlier boxes.

For example, the reference uses pair 1 at −3. Follow the appropriate next-pair column at each update. The lower and reference links agree in this calculation, even though the velocities still differ slightly at the first takeoff. Neither a position count nor a matched movement demonstrates that a controller can reach it.

### What about the other routes?

The [nine recorded endings](reset-chain.md) use two different heights. Eight go through [BBMaths’s low pickup window](box-star.md). This one reaches freefall before Z at update +59, at (−6487, −4280.146973, 5750.198730), outside the low inner cuboid. A filter requiring that cuboid would throw away a real pickup. The [waiting-star cuboid](pickup-windows.md) is for an exposed star. At +59 the box is still intact. The [1541 and 1220 landings](aim-boxes.md) and [earlier rebound groups](rebound19.md) describe other approaches. They are not extra steps required on this one.

## Has a controller route entered one of these cuboids?

One reached the coordinates. **None in the current controller archive had the complete movement at any of the seven checkpoints.** The [comparison](t11-cuboids.html#pillar) includes the action, signed speed and timer. Distances are to the nearest point in the enclosing position box. Several routes use some of the same inputs.

| Checkpoint | Closest inherited A | Action and speed at that visit | Closest released A |
| --- | ---: | --- | ---: |
| Incoming | 23.679 | Decelerating at −293.673 | 23.679 |
| After one neutral movement | 23.845 | Decelerating at −282.360 | 23.845 |
| Landing on 1510 | **0** | Butt slide at +65.946 | 47.488 |
| First takeoff | 15.153 | Freefall at +273.346 | 15.153 |
| Across the rail | 72.165 | Butt slide at +66.603 | 78.986 |
| Landing on 1033 | 114.058 | Butt slide at +66.833 | 143.754 |
| Second takeoff | 223.156 | Decelerating at −304.784 | 241.850 |

The pillar route at sample **2175** reaches (993.0001220703125, −2369.000244140625, −5614.00146484375). The stored yaw −14225 is one of the two we want. Its Z is two binary32 steps more negative than the reference at that X, and it falls outside all 97 exact landing pairs. More important, its timer reads 5, facing is −26552 and speed is +65.945709. The target needs a fresh slide, at least 12,328 yaw units of facing change and about 241.695 more speed. Changing only the X/Z pair cannot supply that.

The [ground calculator](../instrumentation/fast-reset/t11_cuboids.cpp) tried all 65,536 raw X/Y stick pairs for that next ordinary slide with camera yaw 8991 and the stored slide vector. It reproduced the archived next position with (9, 60). Speed ranged from +64.458954 to +66.912056 with a maximum at (−127, 110). No first contact on 903, paired T11 push or takeoff occurred. This still leaves opportunities to change the approach earlier or to switch actions.

The [archive comparison](../instrumentation/fast-reset/t11-forward.csv) uses 51 inherited-A routes with 10,243 recorded observations and 28 A-released routes with 5,314. Shared branches count more than once. The comparator also keeps the subsets meeting the speed threshold, the action and timer, or the action, timer and floor. This limited collection is separate from the larger calculator projections in the other studies. A route outside these observations can still reach these checkpoints.

The [proof and backward search](twin-entry.md) extend this test. The next ordinary slide from the pillar stays below +70 across the model’s steering range. An ordinary supported flight ending in fixed-facing freefall also fails to reach the 1510 landing with the required speed and facing.

## How this was checked

* [TwinCuboids.v](../proofs/TwinCuboids.v) checks both versions' direction tables, the two neutral speed calculations, the horizontal and vertical binary32 additions, coordinate truncation, triangle containment and road-height comparisons. It proves the implication from each incoming cuboid to the next across eight uninterrupted air quarters. It also checks the adjacent heights outside the stated band. One step lower reaches the previous road height on quarter seven. One step higher ends quarter eight at exactly −2369, above the required floor.
* The [calculator](../instrumentation/fast-reset/t11_cuboids.cpp) checks the wall, floor and ceiling tests throughout those incoming boxes. It groups the height dimension by its monotone endpoints and integer floor queries. After landing, it enumerates all representable X/Z pairs in **each** box, including combinations introduced by enclosing the preceding results. It tests both speed choices, checks the yaw reductions and requires both immediate takeoffs. The game has many other state variables. This is a local movement calculation with the listed controls and ordinary static geometry.
* A **new starting point** in a later box can qualify even if the earlier boxes do not produce it. The 97 X/Z matches at the first landing and 170 at the first takeoff include such extra possibilities. The 50-column list starts at update −3.
* The [earlier backward search](twin1510.md) excludes an ordinary supported airborne butt slide to a wider box around the first landing under its assumptions. It doesn't exclude an action change into a fresh slide, a canceled quarter or a different T11 finish. The exact columns tell us where those alternatives would have to rejoin this example.

### Reproduce locally

Run from the PSS project. The [input generator](../instrumentation/fast-reset/t11_static.js) reconstructs 1,126 triangles and the direction tables from the same JP and US initializers used by the proofs. It checks agreement before writing the data to `build/t11-static`. The output tables appear there too. No game runner or emulator is needed.

~~~bash
node instrumentation/fast-reset/t11_static.js
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static \
  -Iinstrumentation/fast-reset instrumentation/fast-reset/t11_cuboids.cpp -o build/t11-static/t11_cuboids
(cd build/t11-static && ./t11_cuboids .)
~~~

Run `node instrumentation/fast-reset/t11_forward.js --check` from this directory to repeat the controller comparison from the saved timer calculator archive. Omit `--check` to refresh its table.

The offline viewer reads no external files when opened. To rebuild the HTML from the calculator's CSV tables, run `node instrumentation/fast-reset/t11_view.js`. Add `--check` to verify the table counts, movement links, reference values and generated output without rewriting it.

For the proof audit use the Ubuntu pipeline with the existing memory limits.

~~~bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.TwinLanding twin_landing_checked PSS.Proofs.TwinApproach twin_approach_checked PSS.Proofs.TwinCuboids twin_cuboids_checked
~~~

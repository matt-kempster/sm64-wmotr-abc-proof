# Why the +309.850 route through 1597 and 1591 falls short

**I would stop trying to replay this particular line.** Mario needs to leave a higher surface to make the first rebound on time. Even if we give him the later rebound on 1591, the ordinary airborne slide carries him too far downhill to make the tested freefall landing on 1541. These are independent obstacles. There is no new controller route or box-star pickup here.

This follows the [fourteen-floor study](rebound14.md). We kept A held and used the static calculator and Rocq. The reset itself still works in the local calculation. What changed is our understanding of the approach and the flight afterward.

## Can Mario get to 1597 on the third air update?

The target is X 5172.882, Y −256.815, Z 5292.661, speed +309.850 and facing +30208. The earlier timing test allowed Mario to snap up onto 1597 from below. It missed something simple. One quarter before that contact, the same road is already under him. If he's low enough to have taken off from the road behind him, he hits 1597 too soon.

| First contact on update 3 | Lowest launch Y in the calculator | Highest nearby support Y | Difference before support tolerance |
|---|---:|---:|---:|
| Quarter 1 | −251.236 | −323.716 | 72.480 |
| Quarter 2 | −259.874 | −319.815 | 59.941 |

[Launch1597.v](../proofs/Launch1597.v) checks both regional meshes. Across the larger support window, every eligible static triangle gives height **at most −287**. Even giving Mario one extra unit on departure only gets him to −286. Clearing the previous quarter requires a launch **above −270**. This covers all four quarters of update three, with a gap exceeding 16 units even under the looser common bound.

The proof uses the [calculator's horizontal windows](../instrumentation/fast-reset/incoming1597.md). The ground query has integer X 4700–5210 and Z 5770–6400. The query before contact has X 5130–5177 and Z 5343–5391. The contact query has X 5152–5192 and Z 5272–5312 on 1597. Rocq checks the earlier triangle and floor acceptance. The conclusion assumes ordinary floor selection, zero vertical speed on takeoff and no intervening change to the vertical motion. The calculator traced the windows back through the walls and tested the 100-unit drop.

### Could Mario take off earlier?

The broader timing search first left three possibilities for this exact target, update five quarter four and update six quarters one and two. The first possible support found for each was on 1605. Mario can face downhill there. The problem is getting off the bank in the direction needed.

* All three timings fail when the launch velocity is within 5120 yaw units (28.125°) of facing.
* Allowing ±20 in X and Z, ±10 speed and ±320 yaw at the rebound leaves eight preliminary timings. All eight fail when velocity is within 1024 yaw units (5.625°) of facing. The ordinary aligned positive-speed entry with up to 10 sideways speed fits that allowance in the calculator.

These are additional calculator results. A launch with independently changed stored slide velocity, different lift or a prior rebound needs a separate test.

## Can the supplied 1591 bounce reach 1541?

Start after the fresh slide has bounced once, at X 5231.28564, Y −222.570633, Z 5069.52881, speed +308.23938, facing +29869 and upward speed +2. The timer is one and the bounce is spent. The target is the [freefall approach to Rory's corner](../instrumentation/fast-reset/pin_feed_inverse.md) at X 1489–1512, Z −2788 to −2765, speed +288.390625 to +291.5, facing −23600 to −23505 and sideways speed +9.5 to +10. Reaching the target would still leave the pickup to verify.

**The turn is possible in the calculator.** [Sampled steering](../instrumentation/fast-reset/early1591.md) reached the final speed, facing and sideways ranges together. By the time Mario descended to landing height those trials were at least 295 units beyond the area in Z. An earlier pass came within 95.12 horizontal units of the reference point while still about 175 units too high.

### Where the two searches separate

Count movement one as the first movement **after** the bounce. [Flight1591.v](../proofs/Flight1591.v) computes the ordinary vertical motion with binary32 arithmetic. Over the 268 quarters checked, crossing the local road from above at this target requires **movement 34, quarter 2**. The previous quarter is at Y −1936.321 and the landing attempt at −1955.071. This is movement 35 when counting the original bounce.

The timer permits a switch to freefall starting on movement 30. At 32, 33 and 34 the reverse search places Mario back over the road. The gap there is below the required 500 units, so he has to switch on 30 or 31. He keeps his facing on the switch movement.

To compare positions, use **Z + 5X/8**. Going west and downhill reduces this number. Comparing X and Z separately would let us use the best X from one turn and the best Z from another. The [two-way calculator](../instrumentation/fast-reset/flight1591.cpp) instead bounds the combination after 26 complete movements. The forward calculation only uses the target speed, facing and switch timing. The backward calculation starts at the target landing.

| First freefall movement | Largest forward bound | Smallest backward bound | Minimum horizontal separation |
|---|---:|---:|---:|
| 30 | 213.510 | 444.018 | 195.47 units |
| 31 | 318.633 | 418.195 | 84.42 units |

The last column divides the gap by the length of the vector (5/8, 1) and rounds down. It measures how far apart the two regions are after movement 26, with 30 quarter-steps left before landing. The box is still farther along the route.

We also widened the start to the whole integer floor cell at X 5231 and Z 5069, with speed +308 to +308.5 and yaw +29853 to +29885. Both switches still fail. Even the closer one leaves at least **83.75 horizontal units** of separation. Repeating the wider run with 16-unit heading bins in place of 32 also excludes both timings.

### Which part is formal?

Rocq checks a separate necessary condition on the final 30 quarters using the JP and US direction tables. It allows speed 287–410, up to 10 sideways speed, lifted yaw 40397–43570 for the first 12 quarters and 41936–42031 for the last 18. Under those conditions, the position measure after movement 26 **plus all subsequent corrections** to that measure must exceed 356. Even with the wider start the forward bound is below 320, so fixing the flight would require more than 36 units of extra correction in that measure. The reverse calculator found no possible wall push in those 30 quarters, including the body checks.

The interval searches, including the forward bound and absence of corrective walls, are calculator evidence. Rocq does not verify the C++ search, a controller history or all ways of landing on 1541. The ordinary flight model assumes the static mesh, no wind, no stopped or canceled quarter, no second landing or change of action before the timer transfer, and no change in the velocity rules. The crossing proof uses the local road queries and ordinary last quarter. A different landing region or an extra reset could change the answer.

## Follow-up on the direct transfers

The [six direct transfers from 1597](direct1597.md) skip the airborne rebound on 1591. At +330 and +350 they meet a different obstacle. By the time freefall is available, every ordinary approach to the target puts Mario too close to the road. A supplied JP check also found that arriving with an unused bounce changes what happens on 1541.

## Reproduce

The [entry test](../instrumentation/fast-reset/incoming1597.md) and [sampled flight](../instrumentation/fast-reset/early1591.md) have their own commands. For the interval check, run from the PSS proof directory in Ubuntu-24.04 with the existing local surface export.

```sh
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/flight1591.cpp -o build/flight1591
calc="$PWD/build/flight1591"
cd ../../../build/pss-tyler/corner-study
"$calc" exact 32
"$calc" wide 32
"$calc" wide 16
```

Each heading bin includes every relevant table entry. The first nine movements keep separate 4 × 4 position cells, subdivide wall queries and branch on uncertain hits. The later movements track the combined position bound as well as X and Z. The search uses the existing joint speed and steering bounds, allowing 513 yaw units per movement. An open interval alone would give no input sequence.

In Ubuntu the selected PSS discipline audit passed under Coq 8.16.1 and CompCert 3.15. All 150 proof modules are connected. The assumption checks returned only allowed foundations.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Launch1597 launch1597_checked PSS.Proofs.Flight1591 flight1591_checked
```

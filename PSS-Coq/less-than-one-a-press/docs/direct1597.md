# Why the six direct flights from 1597 miss the freefall on 1541

**All six fail the same timing test.** To land near Rory’s corner in freefall, Mario would need to start that action while he is still off the side of the road. By the time his slide timer allows it, every ordinary approach to the target puts him back over the road. JP replays also show why simply staying in airborne butt slide is a problem. On first contact he bounces up instead of getting the grounded update we need.

These are supplied ground starts. No route from normal entry or new box-star pickup was demonstrated. The [earlier +309.850 route](flight1591.md) uses an airborne rebound on 1591. These six skip that **rebound**. They still use 1591 as the last ground support before leaving on quarter four over 1652.

## Work backward from the landing

The [target on 1541](../instrumentation/fast-reset/pin_feed_inverse.md) is X 1489–1512, Z −2788 to −2765, speed +288.390625 to +291.5, facing −23600 to −23505, with +9.5 to +10 sideways speed. This is one useful approach to the corner. Other landings might work too.

Count the first air movement as 1. All six launches start between Y −211.887 and −210.659 with zero vertical velocity. The [calculator](../instrumentation/fast-reset/flightDirect.cpp) follows their falls forward and runs the last freefall quarters backward. Movement 33 quarter four is the only crossing. On quarter three Mario is still too high. A landing on movement 34 quarter one looks possible if we only check Y, but a quarter earlier he would already have met the road.

The timer first permits a change to freefall **before movement 31**, after 30 complete air movements. The gap to the floor at the check must exceed 500. Working backward from the target gives the following bounds across all six launches.

| Before air movement | Possible X | Possible Z | Greatest gap above road |
|---:|---:|---:|---:|
| 31 | 2148.163–2215.330 | −2264.771 to −2193.535 | 170.863159 |
| 32 | 1932.711–1978.670 | −2439.079 to −2390.854 | 113.323853 |
| 33 | 1717.137–1744.227 | −2613.489 to −2586.348 | 55.684692 |

The reverse calculation allows up to ten units of side speed in either direction before the last movement and widens the incoming speed for each earlier step. It checks both wall passes and the corrections between movements. No wall in the static search intersects those last twelve quarters. All floor queries in the table find 1220 or 1541. A different stick path earlier in the flight cannot change the timing while these conditions hold.

## Compare actual JP inputs with the calculator

The [forward search](../instrumentation/fast-reset/earlyDirect.md) tried to arrive with the right speed and direction in either action. We replayed the closest qualifying movement 33 quarter four sample for **each start and each action** in JP Wafel. The distances below are to (1500, −2776), in horizontal units. They measure the saved runs, not theoretical minima.

| Supplied ground speed | Facing | Air launch speed | JP freefall miss | JP air slide miss |
|---:|---:|---:|---:|---:|
| +330 | +32000 | +328.664 | 783.276 | 753.222 |
| +330 | +32256 | +328.687 | 785.910 | 784.760 |
| +350 | −32000 | +348.812 | 1006.793 | 1000.703 |
| +350 | −31744 | +348.839 | 1031.483 | 1031.432 |
| +350 | −31488 | +348.867 | 1065.330 | 1079.307 |
| +350 | −31232 | +348.896 | 1080.603 | 1078.790 |

Four runs passed over 1541 on movements 28 or 29, still 291–375 units too high. All twelve were over 1653 by movement 33. The six that did switch to freefall did so on 33, well past the intended landing.

[JP replay details and saved inputs](../instrumentation/fast-reset/direct_jp.md) cover 408 updates with inherited A and no new A press. Sixteen raw inputs selected a different trig table entry than the ideal search requested. That changed 128 updates, by at most 1.356 horizontal units. After substituting the directions JP registered, the calculator reproduced **all ten fields on all 408 updates** from the initial states. This checks the tested trajectories, without certifying every possible branch.

**[Independent JP ROM comparison](../instrumentation/fast-reset/direct_jp.md#independent-jp-rom-check)** Mupen64Plus reproduced all 408 updates and 25 additional updates for the five local action and road-edge comparisons below. Every one of the ten measured fields agreed with JP Wafel on all 433 updates. Each run supplied the initial state once. Only the Wafel test exhausts the sticks after one bounce.

## What if Mario gets to the right place without switching?

In a separate [JP comparison](../instrumentation/fast-reset/direct_tail_jp.md), we supplied a position **three movements before contact**. X 2181.143, Z −2227.624, +295 speed and yaw −23584 were chosen to reach the target. Only the six heights came from the direct launches. This comparison isolates the action problem. It does not bridge the large horizontal misses above.

* With a fresh bounce, Mario reaches (1505, −2786) at +290.950 and rebounds at +37.5 vertical speed. All 65,536 raw stick pairs with inherited A and no other buttons on the following movement gave backward air knockback from one representative bounce. This exhausts one stick decision at one state.
* If the bounce has **already been used**, the same approach grounds Mario there. Centered stick gives a new airborne slide at +285.751 with timer zero. Starting him in freefall also gives a landing and relaunch. Neither supplied change has an input history from 1597.
* At the same Z, moving the starting X from 2275.999023 to 2276.000 puts Mario just over the road edge. JP switches to freefall immediately. He lands at X 1593.490, **81.490 east** of the patch, and loses the speed on the continuation. The edge is at least 60.67 units east of the calculator’s movement 31 range.

## What it takes to reach the launches

The [backward entry check](../instrumentation/fast-reset/incomingDirect.md) found eight first rebounds that could ground Mario in precisely one of the six starting states with a straight full-forward update. Of 884 incoming timing classes, 91 had a possible support and 21 also passed the facing test. None survived the local check for a drop greater than 100 units with ceiling clearance and the two ground wall passes. This assumes an ordinary zero-lift launch with travel within 1024 yaw units of facing. Different grounding inputs and earlier actions are open. Solving entry alone would still leave the timer problem.

## What Rocq covers

[Direct1597.v](../proofs/Direct1597.v) checks the six last support cells on the JP and US meshes. It gives a wider conditional result for any fresh zero-lift departure from Y −220 to −205 under ordinary gravity. Assume the usual air timer, no earlier bounce, normal vertical steps without lost quarters, and ordinary selection of the local road where Mario is still airborne immediately before contact and at the attempted switch.

From the proposed switch through the landing, allow a new facing between −23632 and −23201, speed +287 to +307 and sideways speed −10 to +10 **on every quarter**. Each quarter must follow the table-based airborne movement without an extra position correction. The proof places no horizontal steering restriction on the earlier flight.

Rocq bounds the fall with binary32 rounding. An approach to the rectangle has fewer than 132 completed quarters immediately before contact. This leaves at most twelve quarters for freefall. Each can move at most 63.55 units west, so even the wider calculation puts the switch at X no greater than 2274.6. Rocq checks coverage by the two road triangles, floor acceptance and the failed binary32 comparison against 500. The tighter table, wall search, entry counts and JP action outcomes are separate evidence. The theorem does not establish floor selection for arbitrary game states or exclude all routes through the corner.

## Follow-up

The [rebound cuboids](spent1541.md) led to a verified JP pickup from a supplied bounce on 1601. The six starts above cannot reach the target via one ordinary rebound under the combined timing and calculator assumptions.

## Decision

Retire the six direct freefall lines for this patch. The more useful question is whether another earlier rebound can **use up the bounce** and still leave Mario descending toward 1541 at the right time. Work backward from a grounded contact near (1505, −2786) with the bounce spent. Recompute the vertical history after each proposed rebound. Changing that one action flag in a supplied test leaves the timing unchanged, whereas a real bounce changes both height and fall time. The [specific 1591 rebound](flight1591.md) already failed a separate position check.

## Reproduction

The four linked calculator and replay notes give the commands for each comparison. For the backward freefall calculation, run from the PSS proof directory in Ubuntu-24.04 with the existing surface export.

```sh
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/flightDirect.cpp -o build/flightDirect
calc="$PWD/build/flightDirect"
cd ../../../build/pss-tyler/corner-study
"$calc"
```

The selected audit passed under Coq 8.16.1 and CompCert 3.15. All 151 proof modules are connected. The main result and the new theorem each reported only the six allowed foundations. To repeat the audit in Ubuntu, from the PSS proof directory run

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Direct1597 direct1597_checked
```

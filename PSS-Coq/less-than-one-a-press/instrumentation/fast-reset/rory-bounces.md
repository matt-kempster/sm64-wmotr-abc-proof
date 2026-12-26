# Can a different bounce clear 500 at Rory’s corner?

**Mario can bounce on 1417. In these tests he goes straight from there to 1585.** The best measured gap above the road after hitting 1417 was 472.987. The switch to freefall needs more than 500. The earlier [short catch](rory-origin.md) and [fast landing](../../docs/rory-pin.md) both supply their initial state. The following comparisons start there and use only the pad afterward. Neither starts at the window.

## JP Wafel, inherited A

The two grids vary the direction of the turn before the bounce, changing it once on the way across. Repeated paths count as separate trials. The last column records the highest gap in the next 26 updates of airborne slide after a 1417 bounce. Each one got 16 follow-ups, aiming at four facings over four different turn lengths.

| Prepared launch | Trials | Bounced on 1417 | On 1585 | On 1131 or 1133 | Changed action before bounce | Best after 1417 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Short catch +286.419 | 4,680 | 33 | 563 | 171 | 3,913 | 466.560 |
| Fast landing +301.118 | 21,620 | 70 | 4,268 | 0 | 17,282 | 472.987 |

All 1,648 follow-ups were over 1585 one update later. The fastest 1417 bounces were +244.989 and +258.412 respectively. For the best gap, use the fast launch, aim 16448 yaw units relative to facing through sample 187, then −1024 through the 1417 bounce on 192. Turn toward yaw zero over 16 updates. The gap peaks at 208. A pickup from the fast launch via 1585 was already known.

The two higher rail faces have a different problem. We tested 65 sticks and the first pad of 30 movement sequences on each of 171 bounces. Of 16,245 trials, 13,420 switched immediately to backward air knockback. The 2,825 still in airborne slide went into freefall above the void on 1653 on the next update with the selected follow-up. One example was already at X −7314.724, Z −1828. No recovery to the box was demonstrated.

## Why changing triangles helps so little

The JP and US mesh entries for 1410, 1417 and 1585 share exactly the same plane. For a vertex (x,y,z), compute 4825(y+4034) + 456(z+1778). This is zero on those three faces. Across all 465 nonvoid floor triangles its minimum is −2905. A linear expression on a triangle stays within the range of its vertices. So when the bounce begins on that plane, a change of floor can add at most 2905/4825, about 0.602 units of extra drop compared with extending the plane to the same Z. This argument excludes the death floor, dynamic objects and unrelated changes in Mario’s height.

[rory_planes.py](rory_planes.py) checks the first 29 full updates with exact rational arithmetic on the generated mesh and binary32 direction table. It assumes ordinary rise at most 37.5n − 2n(n−1), two extra units of vertical slack, forward speed increasing by at most 0.16 per update, and no more than one extra unit of net positive Z travel beyond the projected speed. At up to +248 and arbitrary heading the resulting gap is below 499.760. At up to +259 with initial yaw from −16384 to −6500 and turns of at most 512 each update, the gap is below 498.770. Both maxima occur on update 16. The short and fast 1417 samples fit the respective initial speed and heading tests. An exceptional push, extra lift or a different starting plane can break these assumptions. The tighter 498.770 number comes from that finite calculation.

## What Rocq rules out

[RoryApproach.cross_road](../../proofs/RoryApproach.v) combines the JP and US floor checks with [RoryCosine](../../proofs/RoryCosine.v) in the PSS main theorem. Compare any full update from 0 through 29 to the bounce. Start on 1410, 1417 or 1585, and take the second point on any upward static mesh triangle above Y −8191. There is no restriction on X or on whether Mario crosses a seam.

* With total Z displacement at most 248n + 0.08n(n+1) + 1, the gap stays below 499.760 even if we allow Mario to aim along positive Z on every update.
* With starting yaw −16384 through −6500, steering by at most 512 before each projection and nonnegative speed at most 259 + 0.16i on update i, the gap stays below 500. The generated direction tables cost at least 177 units of potential positive Z travel in the first eight updates. The proof allows one extra unit of net Z over the full sum of projections.

Both statements use the rise and vertical slack above. Positive Z here means the direction that lowers the floor under the bounce. The earlier approach to the corner is on a different section of the road. The theorem does not certify an entire input history. Check the total travel and height allowances on each candidate. A wall push, additional lift, a different starting plane or the void can put a route outside this result.

Run [rory_bounces.py](rory_bounces.py) with the project JP Wafel Python and argument `build/pss-tyler/into1044/fast44.m64` from the workspace. Run [rory_planes.py](rory_planes.py) with the same Python and no arguments.

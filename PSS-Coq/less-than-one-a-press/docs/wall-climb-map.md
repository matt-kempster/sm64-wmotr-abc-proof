# Can Mario hug a wall uphill elsewhere in PSS?

**The wall trick can help with positioning if Mario can afford to go slowly.** The local calculation even finds room for a climb of more than 1,250 units of height high up the slide. None of the new strips is a controller run. The [recorded climbs](west-rhythm.md) remain the evidence that a player can actually hold the trick. The speed being replenished on each soft reflection is four. It cannot carry the speed needed for nim’s T11 through a series of ordinary grounded slide updates. The [controller comparison](wall-carry.md) shows how Mario can instead use a single turn at high speed.

The useful question is whether Mario can line himself up **before** building speed. The [controller follow-up on 982](wall-charge.md) succeeds with a series of short bounces along 768 that take him 40.678 units east, then a charge to −400.863. This uses changing angles. The continuous single-angle motion below has yet to be reproduced.

## What the map found

The [calculator](../instrumentation/fast-reset/wall_climb_map.cpp) checks the same JP and US static data as the other PSS searches. It reads no Mario state. Each row below keeps a **continuous** strip of usable geometry together with an angle that can repeat on those two flat planes. Lengths use the indicated horizontal axis. The rise is on the unrounded plane. The game uses integer horizontal lookups, so actual height changes in steps.

| Floor and wall | Uphill direction on the strip | Projected length | Plane rise | Camera offsets for this angle out of 65,536 |
| --- | --- | ---: | ---: | ---: |
| 853 and 817 in the upper tunnel | X −2755 to +2672 | 5,427 | 1,256.669 | 64,792 |
| 982 and 768 at the charging edge | X −5837 to −5742 | 95 | 0.105 | **65,536** |
| 1504 and 1034 below nim’s rail | X 674 to 777 | 103 | 22.199 | 64,792 |
| 1510 and 1037 on the road | Z −5614 to −5461 | 153 | 36.656 | 64,664 |
| 1516 and 1041 | Z −5271 to −5006 | 265 | 42.438 | 65,176 |
| 1584 and 1050 approaching Rory’s corner | Z −3293 to −2811 | 482 | 60.497 | 65,304 |

At **982**, take incoming slide yaw +14867 and facing −1517. The difference is exactly −16384, which the ordinary facing update leaves alone. The wall reflects the stored direction. On the next movement, **13** relative stick bins at full strength can reproduce the incoming yaw while pressing into the wall and causing another speed-four reset. The union of those bins has at least one raw stick for each possible difference between camera yaw and stored slide yaw. The stick can change each update. This covers one steering decision **given** the required direction and uninterrupted contact. The count says nothing about how to acquire that pose, how many updates Mario can stay on the strip, or whether one stick works for the whole climb.

The centerline at Z −1828 reaches X −5742 at Y −3925.24316. In that example X velocity before contact is roughly +3.95. In the [recorded first freefall departure](../instrumentation/east-charge/observations.csv) it was +0.161, with signed speed −42.899 and facing −32727. Mario needs a different release. He also has to get **onto** 982. [The lower-road transfer problem](climb-cuboids.md) remains.

## Where this helps and where it stops

* **Nim’s second launch.** The 1504 strip rises from a lookup height of −2458.889 to −2436.639. Even the upper end is about 87.82 below the [1033 target](t11-clock-link.md). At the next support, 1511, the downhill acceleration along the wall normal changes from 0.269 into the wall to 0.737 away. This overwhelms the gentle steering. [InsideRail](../instrumentation/rail-1023/README.md) separately excludes the usual isolated wall reset on 1023, 1029, 1032 and 1033. A multi-wall push or an airborne crossing has different conditions.
* **Nim’s first launch.** On 1510 the uphill strip runs from X 1058.273 to 1186.668, **away** from the [first reset near X 993](twin-cuboids.md). Even the looser floor-cell range has X at least 1054. On 1515 the same wall gives 0.661 of outward slope acceleration. All five candidate pairs on 1507 and 1508 have at least 0.463 outward. These low-speed positions cannot directly supply a fresh slide at +307.640 or the +268 to +269 landing on 1033. The [1507 brake](route-priorities.md) itself needs a fast entry.
* **A possible link to the lower charge.** On 1584, at Z −3121.20947 the 1050 strip is near X 1504.214 and Y −1984.035. The [window run](../instrumentation/east-charge/README.md) grabs 895 at that Z near X 1444.213 and Y −1881.290. Reaching the point below still leaves about 60 across and 102.745 of height. The observed grab comes from above in freefall.
* **Rory’s approach.** The contact strip runs out at the corner. Wall 1050 ends at Z −2810. All [15 landing cells](aim-boxes.md) begin at or beyond −2788.760742, over 21.239 farther uphill. Under the coast assumptions below even 16.87 is generous. The separate [paired braking pin](pin-sustain.md) calls for at least +281.633 on first contact in the continuous fixed-heading model. The two short post sides on 1220 and 1541 end near Z −1668, about 35 horizontal units from the [usual paired resets](charge-maxima.md) at Z −1644. A sideways correction would still need to become braking.
* **A different bend.** The 851/852 strip has 300 projected units and 81.963 of rise toward the 840/852 bend. [Consecutive paired braking](brake-holds.md) needs more than 188 speed there under its own assumptions. Contact with one wall at four is a different event.

## What the calculator checked

The [complete output](../instrumentation/fast-reset/wall_climb_map.txt) considers 605 vertical walls out of 606. It omits the tilted wall 883 as a climbing surface. It includes 331 slide slopes with normal Y from 0.94 up to but excluding 0.9998477, excluding the distinct slippery surface class. It uses the existing static calculator’s floor grid, lookup and order. This is an independent calculator check. No new Rocq or controller result is claimed.

1. For the last quarter of an isolated light contact, allow two units of push and two units of floor change. Keep truncated columns within the radius-50 band with 0.01 of distance slack, and relax the projected triangle tests. This retains 386 floor/wall pairs. At 332, at least one centerline sample selects the stated floor with no competing wall detected.
2. On each such pair, look for a repeatable direction at a speed-four reset. Test all 4,096 outgoing direction bins, retaining uphill travel with normal velocity from −0.03 to +2.2. Try full relative stick bins with nonnegative forward component. Require inward speed from 0.02 to 2 before the next reflection, unchanged facing at a negative quarter turn, a nonglancing hit and the identical reflected speed and direction bin. This leaves 182 pairs. A miss here leaves other rhythms open. The ten stick checks use the game’s raw axis dead zone, normalization, arctangent and intended-yaw rule for unsquished Mario.
3. Keep each unit interval of the wall’s projected coordinate together with signed normal distance 49.4 to 50.02. Test the enclosing rectangle’s integer floor columns at the support height plus and minus two. Check ceiling clearance, the upper wall’s projected triangle, and potential competing walls at both probe heights across the full height interval. Of the 182 pairs, 171 pass for at least one interval. On 69 the longest contiguous run spans at least 100 projected units. This checks the geometry independently of the trajectory. A complete route needs the entry, quarter-step positions, continued contacts, action, steering, and exit together. Different wall triangles may meet at a seam where these checks stop.

**Why an outward slope matters.** Assume the post-hit slide vector has length at most 4.001 and points into the wall by at most 0.03. Use the [ordinary steering bounds](../proofs/ClimbLimit.v) with coefficient at most 0.05001 in magnitude, normalization 0.998–1.002 and error 0.001 per axis. In the wall-normal direction steering can change the unnormalized vector by at most 4.001 times (0.05001 + 0.05001²). After normalization and error the inward component is below 0.25. A slope term of 0.31 outward leaves at least 0.06 outward before friction. At loss factor at least 0.95 and floor normal Y at least 0.94, that moves over 0.013 outward on the first quarter. Starting within 0.01 of radius 50 with at most another 0.002 of normal distance error per quarter leaves no next hit on that same plane during the ordinary movement. This is the meaning of `away`. It permits a later return, a faster arrival, a different wall or another action.

**Coasting past 1050.** Give the rest of the current movement 4.51 units of positive Z from the last contact. The correction itself has nonpositive Z. Allow ordinary sliding on 1583, 1584, 1541 or 1220 at stored speed at most 4.5, ordinary steering as above and positive friction at most 1.001. The downhill term removes at least 0.992 in Z. Normalization, steering and arithmetic add less than 0.25 to the previous Z velocity. So positive Z speed falls by at least 0.7 per movement, then stays nonpositive at these speeds. Give each of the six possibly advancing movements another 0.01 for position error. Total possible gain is at most 4.51 + 3.8 + 3.1 + 2.4 + 1.7 + 1 + 0.3 + 0.06 = 16.87. That reaches at most −2793.13. This assumes no new push in positive Z, no action change and no interruption. It does not rule out a detour or a new charge.

## Reproduce

From the PSS project directory, check the static tables or create them first with the same Node command without `--check`. Compile and run the calculator in Ubuntu.

```bash
node instrumentation/fast-reset/t11_static.js --check
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -Wall -ffp-contract=off -Ibuild/t11-static "$f/wall_climb_map.cpp" -o build/t11-static/wall_climb_map
(cd build/t11-static && ./wall_climb_map ../../instrumentation/fast-reset/aimboxes.csv) > build/wall_climb_map.txt
diff -u --strip-trailing-cr "$f/wall_climb_map.txt" build/wall_climb_map.txt
```

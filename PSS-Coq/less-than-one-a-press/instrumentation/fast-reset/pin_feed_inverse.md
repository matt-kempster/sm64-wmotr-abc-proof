# Where could the +291 landing come from?

**[Backward search on all fourteen elevated rebound floors](../../docs/rebound14.md)** The first bounce leaves the clock running. A separate follow-up tests which earlier landings could supply a fresh launch.

**The clean drop from the lower slide fails in this calculation.** The [backward calculator](pin_feed_inverse.cpp) worked from the [shifted pair](../../docs/pin-shift.md) back to the last ground step or airborne rebound. Every ordinary unturned drop ran out of room or lacked a supporting floor at the right height. For the airborne slide cases, every remaining possible origin is above Y −906.

The input to this test is a desired ending state. A leftover box means the calculator could not exclude a floor. It gives no controller inputs, and the reader should not take it as a demonstrated route. The interval tests here are separate from Rocq.

## What is covered?

The main target includes **all real positions in X 1489…1512 and Z −2788…−2765**, with speed +290.5…+291.5, facing −23600…−23569, and sideways +9.5…+10. I tested the entire combination, including velocities or positions that may not produce a pickup. The separate aligned target has X 1494, Z −2786, speed +291.265625, facing −23216 and no sideways component. This second approach is still in airborne butt slide after a rebound. It must stay in that action until landing.

Each case varies the number of completed updates since leaving support, the quarter of the last movement, and the rebound speed when applicable. A single case can cover a continuum of positions and different input histories.

| Target and incoming action | Timing cases | Excluded | Still open | Height of the remaining support boxes |
|---|---:|---:|---:|---|
| Main, ordinary freefall from vertical speed zero | 648 | 648 | 0 | None |
| Main, airborne slide then timer transfer, no bounce | 544 | 492 | 52 | −214 to +771 |
| Main, one rebound then timer transfer | 11,080 | 10,856 | 224 | −559 to +357 |
| Aligned, one rebound without timer transfer | 11,912 | 11,852 | 60 | −906 to −283 |

### Wider tests

I repeated the calculation in two larger regions. Both use the whole landing rectangle. The counts below **replace** the corresponding narrow results when combining the branches. In particular there are 350 surviving timing boxes in 24,184 cases.

* `extended` covers +288.390625…+291.5 with yaw −23600…−23505 and +9.5…+10 sideways, including the slow example from [the flight search](pin_shift_flight.md). All 648 direct falls still fail. There are still 52 possible transfers without a rebound. With a rebound, 230 survive, including six extra cases. Rebound is on updates 1…8 and there are 30…41 full movements afterwards. The support heights and floor list below still bound these cases. Including the last partial update there are at most **46** air movements in any surviving transfer case. The smallest local drop in road height is 4.290.
* `wide` covers +290.5…+292 with yaw −23248…−23201 and zero sideways, including the three successful facing bins from [the aligned flight](pin_feed_actions.md). Eight additional cases survive. All 68 boxes have a rebound on updates 1…6 and 26…32 full movements afterwards, at most **34** in total including the landing. Y is between −905.226 and −281.241 in the printed boxes. The list of possible triangles stays the same.

Each timing limit comes from the largest sum **within a surviving row**. Extrema of the separate columns need not coincide. The [forward calculation](pin_feed_high.md) checks the speed available at the required height.

The no-bounce cases that survive have 33…45 full movements before the final partial one. The remaining rebound-and-transfer cases all require a rebound on updates 1…8, followed by 30…40 full movements. The possible rebound triangles are 1551, 1557, 1558, 1564, 1565, 1582, 1588, 1591, 1592, 1597, 1599, 1601, 1602, 1606, 1612, 1614 and 1615.

The aligned cases all rebound on updates 1…6, then take 27…32 full movements. Their possible rebound triangles are 1548, 1549, 1550, 1552, 1553, 1597, 1599, 1601, 1602, 1606, 1612, 1614, 1615 and 1619. A useful follow-up is to check whether Mario could arrive at any of these elevated floors with such an early rebound and enough speed. A floor at the right height can still be in entirely the wrong direction.

## How the calculator rejects cases

* **Last quarter.** I allowed an unsnapped Y between −1965 and −1940. Reversing both air wall checks and the possible body checks at the preceding position gives a main-target predecessor at X 1546.44…1569.79, Z −2743.69…−2720.33. The last quarter drops the road by at least 4.390 units from either target’s predecessor. If Mario was at or above that road, vertical speeds −16 and gentler cannot land there. The timing counts include the boundary at −16 and omit gentler cases. For the aligned case I also used the previous road height of at least −1939 and the known landing floor height below −1942.60.
* **Turn and speed.** Earlier speeds can vary between 0.16 less and 2.86 more per movement, and freefall can add up to 10 sideways. Airborne slide can turn by up to 512 yaw units per update. The last sliding movement before freefall already uses the same facing as the first freefall movement. When a later check requires an earlier transfer, the calculation runs again with the smaller steering allowance.
* **Timer.** A rebound after update i gives +2i vertical speed up to the cap of +37.5. The capped case permits any rebound at update 19 or later. The calculator uses the earliest possible timer age for compulsory transfers and permits an arbitrarily old timer for possible transfers after a capped bounce. It checks for the presence of any floor close enough to avoid a mandatory transfer. Over the road it also checks where a voluntary choice of transfer time would fail because the floor is too near. The body tests use the position after the two body wall passes. The relevant game check is in `act_butt_slide_air`.
* **Time limit.** All four landing quarters are included. The maximum static support vertex height is +7035. Even granting +37.5 for the first 29 steps, the next 137 at −75 would put Mario below −1965 by step 166. The last part of any flight with 66…165 completed updates is identical for this screen. During the first 37 updates traced backward, vertical speed has already reached −75 and the timer would be old enough to transfer. The program stops with an error if any of those longer cases would require looking farther back. It did not do so on either target.
* **Geometry.** The [wall calculation](pin_turn_geometry.cpp) keeps every possible predecessor of each static wall query in an outer box, including simultaneous wall contacts and the option of no displacement. It allows 0.002 position error per backwards quarter. At an ordinary drop it also reverses both final ground wall queries and allows 130 units of motion on each horizontal axis back to support. All supports get a one-unit vertical margin. The test allows any matching projected floor without requiring the game to select it first. For a bounce it requires normal Y of at least 0.9848077.

## What remains outside the result

This assumes ordinary uninterrupted dry movement, inherited A, the stated final action and velocity bands, normal gravity, no object impulses, no extra air action or facing reset, and no canceled movement or vertical correction. The final approach comes from at or above the road. An unusual floor selection from underneath, a canceled quarter, another landing, a different launch action or a different finish can fall outside this calculation. A route starting on 982 could also leave the model by first gaining enough height to reach an elevated origin. The screen rules out these modeled continuations from low origins, without ruling out normal controller play as a whole.

## Reproduction

From the PSS proof directory in Ubuntu-24.04, with the existing local PSS surface table, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_feed_inverse.cpp -o build/pin_feed_inverse
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_feed_inverse")
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_feed_inverse" aligned)
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_feed_inverse" extended)
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_feed_inverse" wide)
```

Rows marked `i0` use ordinary freefall. Rows `i1` through `i18` give the rebound update. Row `i19` covers capped rebounds and `i20` covers a slide that transfers without first bouncing. The surviving boxes are printed before the totals, with independent trials possibly listed in a different order on each run.

# The 134 remaining freefall cases into 1033

**None of the 134 cases delivers this landing by an ordinary, supported freefall.** All 134 still have possible airborne locations if we ignore where the flight starts. Requiring the same Mario to leave the road, get past the rail and reach the landing removes every case. This is a conditional calculator exclusion with separate Rocq bounds. It does not settle all routes to the star.

| Requirement added | Cases left |
| --- | ---: |
| Earlier six-movement screen | 134 |
| Full backward flight with no support requirement | 134 |
| Maximum launch projection from a live support or a wall push | 24 |
| Same departure survives the fine height checks and intermediate projection limits | 22 |
| Compatible support, broad last ground quarter and possible drop of more than 100 | 7 |
| Independent forward flight into the required landing patch | **0** |

The last test even grants a ground quarter in any direction within the horizontal component limits. Narrower tests of an aligned or sideways departure are useful diagnostics, but none is needed to remove the last seven.

The target is the [small landing patch](t11-clock-link.md) with +268 through +269 speed, facing −13872 to −13857, and slide velocity aligned with facing. This is a test of whether Mario can get **to** that patch. A successful continuation from the patch alone does not establish access.

## What changed

The [first pass](t11-join.md) reversed only the last six movements. Of 288 timing and depth combinations, 134 were still open. The [full calculator](../instrumentation/fast-reset/t11_sweep.cpp) reads those 134 rows directly and continues all the way to the departure, including every quarter of every earlier air movement. It does not select a favorite route or require one particular wall.

Each case has three identifiers. The first is duration in full movement updates, including the landing update. The second is the quarter of that final update when Mario lands. The third is the low endpoint of the possible pre-snap depth interval. The two depth bands still in play were 0 to 14 and 14 to 50 units below floor height. The endpoints overlap. Counts refer to rows in a table, not to distinct positions or probabilities.

The [source-side calculation](t11-sources.md) checks the actual launch slopes, movement direction and drop. The [forward calculation and Rocq argument](t11-forward-band.md) independently check approach to the last six movements. Our departure tables use exactly 8 through 25 updates. A fall longer than 25 updates has the same last six vertical speeds as the 25-update case. The separate forward argument handles the longer durations.

## Which timings survived the launch checks?

| Duration | Earlier six-movement screen | Launch projection | Fine height and projection checks | Possible support and drop |
| --- | ---: | ---: | ---: | ---: |
| 8 | 3 | 1 | 1 | 1 |
| 9 | 8 | 7 | 7 | 6 |
| 10 | 8 | 8 | 8 | 0 |
| 11 | 6 | 6 | 6 | 0 |
| 12 | 6 | 2 | 0 | 0 |
| 13 | 7 | 0 | 0 | 0 |
| 14 through 25 | 96 | 0 | 0 | 0 |

Each of the last seven cases had some overlap between the possible launch and support regions. The [direct forward test](../instrumentation/fast-reset/t11_forward_join.cpp) starts again at every possible broad exit, ignoring the reverse-flight boxes. It even permits Mario to continue moving after a collision or an early landing would ordinarily end the action. The table gives the minimum separation between those final boxes and the required landing box. For each pair, take the largest gap on X, Y or Z. Then take the smallest such gap over all pairs. Values are rounded down. A positive gap rules out overlap but does not measure how close any controller attempt got to the star.

| Duration | Landing quarter | Landing depth band | Minimum separation |
| --- | --- | --- | ---: |
| 8 | 4 | 0–14 | 36.426 |
| 9 | 1 | 0–14 | 34.386 |
| 9 | 2 | 0–14 | 39.954 |
| 9 | 2 | 14–50 | 3.643 |
| 9 | 3 | 0–14 | 39.791 |
| 9 | 3 | 14–50 | 3.643 |
| 9 | 4 | 14–50 | 3.643 |

In particular, the nine-movement, quarter-two, shallow landing briefly left room for a large sideways departure. Even the broader set of ground directions leaves a gap above 39 units at the landing.

## What is coupled

Mario starts freefall with vertical velocity zero. Gravity subtracts four units per movement down to −75. Reversing one quarter restores that quarter's fall. The fixed facing gives a velocity component along the road and another across it. Freefall with no wind preserves facing, permits sideways speed up to ten and changes positive forward speed by at most +0.16 or −2.86 per update in the checked branch. The sideways component on the last update is zero to produce the aligned stored slide vector. The screen does not require a matching camera history.

The [probe logic](../instrumentation/fast-reset/t11_probe.h) inverts the actual order of the two air probes and the two body probes before each movement. The calculator subdivides possible wall misses and retains unresolved subregions. Earlier upper hits respect the head-on angle test. An airborne lower-only hit can continue if grabbing a ledge could fail. A mandatory grab removes the branch. Even when Mario misses the grab he still has to take the push. An earlier compulsory landing ends the flight.

The calculator allows independent extremes of speed and sideways motion in each quarter. These grant Mario extra choices. Potential contact lists retain entire source cells, with one-unit subdivision on the first six reversed movements and four-unit subdivision earlier. More than 24 boxes after a quarter can be replaced by their common enclosing box. Coordinate rounding slack is 0.002 per quarter and the velocity bound has 0.001 extra tolerance. Surviving boxes can include paths that no controller produces.

## A second check for nearby starts

For earlier supports we use the same projection as the rail calculations, P = 2X − Z. Every nonempty wall query in the relevant height band ends at P ≤ 10,550, including queries with several simultaneous pushes. The source tiles also fit below that threshold. Allow the last ground quarter as much as (269 + 25 × 2.86 + 1) / 0.98 / 4 + 0.051 along **each** horizontal axis. That allowance covers a 2% speed mismatch and an extra unit of speed. Even added to a body push it keeps the departure below P = 10,815.

When working backward, an air quarter without a push adds more than 130 to P. If Mario needs to be beyond 10,550 with at least three earlier quarters still to go, no previous push can restore that position. Three uncorrected quarters put the required start beyond 10,815. This particular cut is only for the grounded origin described here.

For any row that could start at P ≤ 10,815 the calculator repeats the full flight in two-unit landing depth slices (311 slices across the 24 remaining rows) using four-unit subdivision. A location must pass both calculations in all three coordinates. The initial full flight retains all cases before that additional ground assumption.

## Artifacts and reproduction

* The [case table](../instrumentation/fast-reset/t11-sweep.csv) gives counts at each stage and lower projection estimates. A blank projection means the stage was empty or the flight was too short to have that stage.
* The [six-movement table](../instrumentation/fast-reset/t11-six.csv) is before the first body probe of the last six movements. The [quarter 11 table](../instrumentation/fast-reset/t11-mid.csv) gives required positions after air movement three, quarter three.
* The [full backward table](../instrumentation/fast-reset/t11-coarse.csv) describes possible starts before ground restrictions. The [supported candidates](../instrumentation/fast-reset/t11-departures.csv) still need to be checked against the actual launch. Each box ID is local to its timing and depth combination.
* The [log](../instrumentation/fast-reset/t11-sweep.txt) records the wall and motion bounds. Run `bash pipeline/check-t11-freefall.sh --sweep` from the PSS proof directory to reproduce the calculations.

For the long-flight argument, independently waive every forced ledge grab and head-on wall stop during the final six movements. The 80 timing rows at durations 16 through 25 give the **same** six-movement boxes. For 8 through 15 use the direct forward check instead. The following commands reproduce the long-flight comparison after preparing the usual static tables.

~~~bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
    "$f/t11_join.cpp" -o build/t11-static/t11_six
(cd build/t11-static && ./t11_six --six > ../six-long.csv)
awk -F, 'NR == 1 || $1 >= 16' "$f/t11-six.csv" | diff -u - build/six-long.csv
~~~

The numerical exclusions use static collision lists and ordinary in-bounds movement. Canceled quarters, action changes, a different initial vertical speed or a different landing can invalidate the hypotheses. No emulator, supplied start or modified game state is used.

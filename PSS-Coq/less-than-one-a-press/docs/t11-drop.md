# Can Mario leave any of the 25,941 columns?

**None of the 25,941 supports gives a drop of more than 100 units in the required aligned direction.** This is a check of the last ground quarter before seven uninterrupted freefall movements ending on floor 1033. It does not rule out every approach to that floor.

The earlier [seven-movement check](t11-arrival.md) found 17 possible air starting boxes that overlapped 966 tiles after allowing very generous ground motion. That calculation separately allowed a drop somewhere in an air box and a floor somewhere in the corresponding support tiles. A usable edge needs both facts on the same step. Here we actually move from the supports, take the walls in order, and ask the game’s floor question again.

## The edge is missing

The [input mask](../instrumentation/fast-reset/t11-drop.csv) lists every support column. At each X, the first and last Z in a row are inclusive. A column represents the horizontal positions whose coordinates truncate to that integer pair. **The CSV is a list of places tested. No row certifies a departure.**

| Test | 1507, 17,225 columns | 1508, 8,716 columns |
|---|---:|---:|
| Required aligned motion on the recorded slope | ≤11.218 | ≤6.760 |
| Any westward and positive-Z motion up to 72.56 per axis, with or without body corrections | ≤20.678 | ≤7.332 |
| First quarter, any direction in the forward half-disk, after body checks | ≤19.619 | ≤9.881 |
| Same first quarter even when elevated up to Y −2264.75 | ≤25.297 | ≤15.678 |
| Columns passing the strict drop test in any of those rows | **0** | **0** |

These numbers round **up** from [interval bounds](../instrumentation/fast-reset/t11-drop.txt). They are not attained maxima. In the first row the largest bounds occur from (X 1699, Z −6235) toward (1629, −6215) on 1507, and from (1680, −5600) toward (1609, −5587) on 1506. In the broader westward test they occur from (1703, −6232) toward (1586, −6133) on 1507, and from (1680, −5600) toward (1607, −5601) on 1506. A fresh body correction is allowed in that row, so the total displacement may exceed the intended ground motion.

The important distinction is **which way Mario is moving when he gets there**. A point very near a rail can look like an edge if we let him move straight outward. The wanted freefall faces mostly west, so its ordinary aligned approach moves back along the road.

## What we checked

The [calculator](../instrumentation/fast-reset/t11_drop.cpp) imports the original [flight intervals](../instrumentation/fast-reset/t11_fall.cpp). It asserts the same counts, selects each floor at its own binary32 height, and expands each integer column in both axes to cover the entire range of sub-unit positions. For negative Z the range extends one unit toward more negative numbers. The included neighboring endpoints can only add possibilities.

* The terminal model has speed +268 through +269, facing −13872 through −13857, no wind, action change or skipped quarter, and zero initial vertical velocity. Ordinary high-speed freefall changes forward speed by at most +0.16 or −2.86 per movement. Seven reverse movements give an initial range contained in +266.8 through +289.2. All 16 facings share the same sine and cosine entries.
* Mode 0 takes that speed along the facing with up to 10 units of lateral velocity either way. It scales by the actual support normal Y and divides by four, retaining extra slack of 0.002 per axis. This check starts right before the ground quarter.
* Mode 1 removes the exact speed and normal correlation. It allows independent steps toward decreasing X and increasing Z up to 72.56 per axis, plus 0.001 in the opposite direction, with or without a preceding pair of body corrections. This contains the aligned case even if a body correction changes the supporting slope.
* Modes 2 and 3 check a fresh first ground quarter after the body probes. The intended displacement may point anywhere in the forward half-disk of radius 72.56. The interval cover keeps a little extra radius and even allows a backward component of 0.5. Mode 3 permits a higher body position between the source floor and Y −2264.75, covering the upper end of the original flight interval. The floor query uses the lower endpoint of Y and the drop comparison uses the upper endpoint. A higher query can only admit additional higher floors. If no floor is eligible at the lower endpoint, any newly eligible floor is too high to permit the drop in this narrow band.
* The two body probes use offset/radius 60/50 then 30/24. The ground probes run in the opposite order, 30/24 then 60/50. Each probe uses the same starting point for each triangle’s distance test and sums possible pushes in order. This uses the existing static JP mesh and interval procedures from [twin1510.cpp](../instrumentation/fast-reset/twin1510.cpp) and [motion.h](../instrumentation/late-1042/search/motion.h). There is no cumulative push budget.
* In `perform_ground_quarter_step` in `src/game/mario_step.c`, a missing floor stops the ground step. Otherwise the next Y must be **strictly greater** than the selected floor height plus 100. We grant ceiling clearance. The calculator uses exact truncated floor columns and caches the lowest eligible height in small tiles. A tile minimum lying outside a queried rectangle is used only to discard a whole tile when it cannot improve the current bound. Otherwise the intersecting columns are scanned individually. Near a possible drop we split the intended motion, preserving all possible wall branches. Any unresolved leaf fails the check.

Since even the enlarged ground regions fail, the result does not depend on what happens at a later ledge-grab check. It is independent of the wall checks along the subsequent flight. Sideways or reversed travel without the first-quarter body checks, movement with a different origin height, a different number of air updates, a nonzero initial vertical velocity, altered velocity or action during the flight, and departures outside the tested supports require separate evidence. The top-level verdict is a static calculator exclusion for these conditions. No new Rocq theorem, controller sequence or emulator state is supplied here.

## Reproduce

Run the [combined check](../pipeline/check-t11-freefall.sh) from the PSS proof project in Ubuntu. It rebuilds the current flight filter, reproduces the legacy intersections separately with `--legacy`, then checks the 292 input runs and the full ground pass. The same command verifies the independent [forward calculation](../instrumentation/fast-reset/t11-free-forward.txt), the [archived controller comparison](../instrumentation/fast-reset/t11-pass.txt) and the backward calculation through seven movements. Generated results are in `build/t11-freefall/`.

~~~bash
bash pipeline/check-t11-freefall.sh
~~~

For the same tests with the [extended flight timings](t11-join.md) through the terminal-fall cases, run `bash pipeline/check-t11-freefall.sh --timings`. Those outputs go to `build/t11-freefall-timings/`.

For a standalone repeat of just the ground check with the existing static calculator data, use the commands below. On Ubuntu under WSL, substitute `node.exe` for `node` if Node is installed on Windows.

~~~bash
node instrumentation/fast-reset/t11_static.js --check
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
  "$f/t11_drop.cpp" -o build/t11-static/t11_drop
(cd build/t11-static && ./t11_drop ../drop-columns.csv > ../drop-summary.txt)
diff -u "$f/t11-drop.csv" build/drop-columns.csv
diff -u "$f/t11-drop.txt" build/drop-summary.txt
~~~

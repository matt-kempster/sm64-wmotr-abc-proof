# The seven-movement freefall cannot deliver this landing

**The last problem is a forced collision.** To line up the landing on floor 1033, Mario would have to finish the third quarter of movement three inside the area where wall 975 pushes him away. A failed ledge grab would leave him on the wrong side of that gap. The calculation rules out the whole seven-movement approach to this target even if Mario could start the fall anywhere.

This is a [static calculator result](../instrumentation/fast-reset/t11-join.txt). The [independent forward calculation and Rocq checks](t11-forward.md) cover complementary parts of the argument. We did not place Mario at an artificial start or run an emulator.

## What the path has to do

The earlier [freefall screen](t11-arrival.md) allowed 17 possible departures, with 966 overlapping support tiles and 25,941 distinct integer support columns. All used freefall movement seven, quarter four, no more than 14 units below the floor before the landing snap. Those intersections granted Mario the ability to miss a wall anywhere in a cuboid if he could miss it somewhere in that cuboid.

The [shared wall check](../instrumentation/fast-reset/t11_probe.h) now subdivides the no-contact branch. The ordinary [freefall search](../instrumentation/fast-reset/t11_fall.cpp) uses this check by default. It examines the possible lower contacts when the upper probe misses, accumulates each ordered list’s push and rejects a still-airborne continuation only when a grab is compulsory. An upper hit takes priority. A landing takes priority over a ledge test. If the returned wall is ambiguous, the routine retains the possible continuation. The older search is available solely for comparison with `--legacy`.

To isolate the geometry, the [independent position test](../instrumentation/fast-reset/t11_join.cpp) uses the same inverse but grants every failed grab and lets even head-on wall hits continue. The table shows outward-rounded limits for the last candidate timing. A quarter is one of the four movement steps per update.

| End of air quarter | X | Y | Z |
| --- | --- | --- | --- |
| 28, before snapping onto 1033 | 680.325 to 680.357 | −2362.820 to −2348.819 | −5775.458 to −5775.394 |
| 12, after enforcing the possible wall miss | 1829.49 to 1835.35 | −2282.53 to −2276.78 | −6116.28 to −6106.74 |
| 11, required after all pushes | 1893.8 to 1904.1 | −2280.6 to −2274.7 | −6135.5 to −6120.2 |

The body probe at the start of movement four can involve wall 1190. Working back past it leaves very little freedom at quarter 12. At quarter 11 the reverse search finds **no wall list, including a complete miss, that can leave Mario in the required cuboid**. No cost or distance budget for earlier wall pushes enters that conclusion.

### Would a failed ledge grab let Mario through?

Take the required quarter-11 endpoint itself as the intended location. The upper probe misses. The lower probe has exactly one hit, wall 975. The signed distance to its plane must be between 6.58 and 23.52 units in this cuboid, but the radius-50 collision puts Mario between 49.65 and 50.35 units away. These are outward enclosures. A failure to grab a ledge does not undo the push.

There is a second problem if the game proceeds to the ledge test. The vertical velocity is negative. The horizontal push dotted with velocity is strictly negative throughout the check. From the **corrected** position, the game tests a point 60 units behind the wall normal, with a floor search starting 160 units above Mario. All 40,033 interval lookups, counting repeats, select floor 1177 between 116.81 and 123.70 units above him. That clears the strict 100-unit threshold and forces a grab at that test. This diagnostic concerns the attempted uncorrected endpoint. The separate reverse check also covers corrections arriving from elsewhere.

## Coverage

* Use the [landing patch and aligned slide vector](t11-clock-link.md) on 1033. All 66,177 position pairs on its enclosing binary32 rectangle are included, with incoming speed +268 through +269 and facing −13872 through −13857. The proven local finishes inside this rectangle still require their own precise inputs.
* Start the uninterrupted fall at vertical velocity zero. Gravity removes four units per movement down to −75. Allow normal in-bounds static air quarters and the two body checks before each movement. Exclude earlier landings, canceled or out-of-bounds steps, wind and action changes. No earlier support, ground direction, release controller, speed source, stored slide yaw or camera sequence is required.
* Facing is fixed throughout ordinary freefall. Allow independent sideways speed up to ten units on every earlier movement. At touchdown require velocity aligned to facing. The prior speed interval expands by −0.16 to +2.86 per reversed movement. This grants more steering flexibility than an actual stick. No extra A press, controller setup or camera timing is inferred.
* Use the calculator’s ordered static wall lists, original-point distances within one query and binary32 arithmetic. Reverse the lower air probe before the upper probe, then reverse the two pre-movement body checks at movement boundaries. Keep the entire possible input region of each contact list, including contacts that normally stop freefall or trigger a grab. Any wall count allowed by the geometry is admitted. The 101 units per listed face in the block filter cover a radius of at most 50 on either side of one plane plus rounding.
* The one-unit subdivision tolerance retains each possible source box in full. Wide identity regions can remain unsplit, and larger sets can be replaced by their enclosing box. Both operations only add possibilities. The reverse motion includes 0.002 units of slack per axis per quarter, plus 0.001 in speed. The independent grab diagnostic uses 0.25-unit horizontal tiles and every integer query within their enclosures.

## Longer falls

All four landing quarters and all four pre-snap depth bands fail after seven freefall movements. For longer durations we checked just the last six movements. The four bands cover 0–14, 14–50, 50–70 and 70–79.02 units below the selected floor, with shared endpoints. The last six movements have identical vertical velocities from movement count 25 onward because gravity has already reached its cap.

Across 18 duration classes from eight through 25 or more movements, the suffix check excludes 154 of 288 timing and depth combinations. All depths of 50 or more fail. At eight movements, only a landing on quarters two through four less than 14 units deep remains open. The [complete flight and support checks](t11-sweep.md) now exclude all 134 surviving timing cases at durations 8 through 25, under the documented assumptions. They do not use an emulator or supply an initial state. A different landing, nonzero initial vertical velocity, intervening action or movement cancellation also falls outside this exclusion.

## Reproduction

From the PSS proof directory with the existing static-table generator, use the following commands. Omitting `--timings` runs only the seven-movement check.

~~~bash
node instrumentation/fast-reset/t11_static.js
f=instrumentation/fast-reset
g++ -std=c++17 -O2 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
    "$f/t11_join.cpp" -o build/t11-static/t11_join
(cd build/t11-static && ./t11_join --timings > ../join-check.txt)
diff -u "$f/t11-join.txt" build/join-check.txt
~~~

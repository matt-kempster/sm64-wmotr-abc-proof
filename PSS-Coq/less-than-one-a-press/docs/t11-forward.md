# Seven freefall movements from 1507 or 1508

**The launch and landing calculations disagree by more than 10.86 units in X by the third quarter of movement 3.** This matters even if Mario could get off the ground in precisely the right action. The collision calculator cannot bring him far enough east early in the flight.

The destination in this check is the [cheaper launch on 1033](t11-clock-cover.md), immediately before the first uncapped butt-slide update. The target has X 680.3255615 to 680.3568116, Z −5775.457032 to −5775.394531, selected floor Y −2348.819091796875, speed +268 to +269, and facing −13872 to −13857. Only some of those states have a successful continuation. The earlier assisted double reset [lands farther east](t11-arrival.md), near X 691.21 at +301.0932.

## Why 25,941 checks can be done together

The [original backward pass](t11-arrival.md) kept 17,225 integer support columns on 1507 and 8,716 on 1508. At each one, the queried floor exists at a plausible height for departure. That test allowed different points inside a box to satisfy successive collisions. It did not produce 25,941 input histories.

The [forward calculator](../instrumentation/fast-reset/t11_free_forward.cpp) encloses all fractions of all those columns, including some extra columns and boundary points. It grants Mario a displacement of up to **73 units in either direction along each axis** on the final ground quarter, regardless of facing. It keeps the two pre-input body probes optional on the ground, resolves the two ground probes, and starts freefall. It grants that action even if there is no appropriate edge. No 100-unit drop, no particular action on the ground and no successful stick sequence are needed for this forward calculation.

In the air, the four-unit horizontal boxes stay separate until they overlap the same grid cell. Splitting each output across all intersected cells, then taking the smallest enclosing intervals in each one, can only admit extra possibilities. The wall routine branches over possible contacts, respects the ordered pushes within each probe and keeps the uncorrected point for the collision tests within that probe. Each air movement begins with the two body probes, then four quarters using the high and low air probes in that order. We allow every lower-only ledge check to fail and let Mario continue through ordinary blocking contacts and even past intermediate floor checks. Static horizontal pushes still happen. A canceled movement, missing-floor fallback or a displacement outside this sequence calls for a different test.

| [Forward survey](../instrumentation/fast-reset/t11-free-forward.txt) | Support records including overlaps | Upper X after quarter 11 | Horizontal miss after quarter 28 |
|---|---:|---:|---:|
| Cover the original 25,941, Y −2270.56 to −2264.75 | 26,055 | 1882.937 | >43.12 |
| Both triangles, Y −2279 to −2264.75 | 74,142 | 1882.937 | >25.26 |
| Both triangles, every height up to −2264.75 | 183,049 | 1882.937 | Stopped at quarter 11 |

The spatial bounds use a slightly enlarged target rectangle and ignore height at quarter 28. The 43.12 and 25.26 values are distances to a **landing patch on the rail**, not distances to the star or to the nearest reachable route. The 74,142-record survey uses the full height range for a landing on quarter 28 with a snap of 0 to 14 units. Starting at zero vertical speed, gravity gives vertical speeds 0, −4, −8, −12, −16, −20, −24. The total drop is 84 units. A higher departure than −2264.75 could not reach this floor in any of the four landing quarters in movement 7.

The [separate backward calculation](t11-join.md) requires **X ≥1893.8 at quarter 11** on the seven-movement, quarter-four, shallow landing. The 10.86-unit discrepancy follows before imposing the exact ledge response on 975. At its required point, ignoring the push is impossible. A low hit alone can bypass a hard wall impact if Mario fails to grab the ledge. Here the push opposes motion, and the ledge query selects 1177 more than 116.81 above him. In a normal airborne quarter that reaches this check he would grab it.

## Where the controller and Rocq enter the calculation

* In `mario_actions_airborne.c`, ordinary freefall with no new B or Z uses `common_air_action_step` with the ledge-check bit. Earlier B or Z can change the action and leaves this particular family. The direction for horizontal movement is fixed. Stick input adjusts speed and can add up to ten units of sideways velocity each movement.
* In `mario_step.c`, the upper probe runs before the lower one. The floor and ceiling branches run before the ledge check. With the ledge bit set, an upper miss and a lower hit call `check_ledge_grab` with the difference between the intended and corrected positions available. Rising or being pushed along the velocity prevents a grab. The remaining floor test uses the corrected point minus 60 times the returned wall's horizontal normal and queries 160 higher. A height gain strictly above 100 gives a grab. Failed grabs return the ordinary no-event result. That return cannot erase an earlier nonzero result on the same movement. An actual landing can replace one.
* If freefall reaches 1033, the [slippery landing handoff](t11-clock-link.md) could preserve the motion into butt slide. For example, with fixed facing −13863, centering the stick on the last freefall update at +269.600006103515625 gives +268.25. In this seven-movement case, the fall cannot trigger the below −55 hard-landing test. The missing connection is earlier.

[FreeRail.v](../proofs/FreeRail.v) checks the ordered ledge guard, call arguments, success and failure returns, and the freefall request in generated JP and US Clight. It uses the existing air-steering and impact checks. It also proves a separate **binary32 displacement bound** for either version. Assume regular positive-speed freefall updates as in `Drift.fast` with valid stick magnitude, speed in the checked high-speed branch, an in-bounds starting position, facing in the 16-value bin and terminal speed +268 to +269. Across up to six subsequent updates the post-input speed used for movement stays in [267,287]. The real direction tables and rounded quarter additions then give **ΔX in [−71,−64] and ΔZ in [13,20]** before collision. The forward calculation grants every pair in this rectangle independently on every quarter.

Rocq does not execute the complete action code, wall lists or box propagation. The exclusion combines the proved movement bound with external static geometry calculations. Changing to freefall halfway through a jump, starting with a different vertical speed, following a different heading, staying airborne for longer, or landing elsewhere requires its own check. This does not settle nim’s T11 or PSS.

## Reproduction

Use Ubuntu from the PSS proof directory and the [standard calculator tables](rail-all.md#reproduce-the-result).

~~~bash
f=instrumentation/fast-reset
g++ -std=c++17 -O2 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
    "$f/t11_free_forward.cpp" -o build/t11-static/t11_free_forward
(cd build/t11-static && ./t11_free_forward) > build/forward-review.txt
diff -u --strip-trailing-cr "$f/t11-free-forward.txt" build/forward-review.txt
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
    --build-timeout 1500 --assumption-timeout 1500 PSS.Proofs.FreeRail free_rail_checked
~~~

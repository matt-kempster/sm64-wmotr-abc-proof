# Reaching the slower landing on 1033

**The +268.25 finish works once Mario is there. An ordinary airborne butt slide cannot supply the landing under the movement rules below.** This applies to the [100-speed cover](t11-clock-cover.md), including its 2,449,027 successful position and speed combinations, and both [cheaper edge finishes](t11-clock-edge.md). A landing from another action or a different place to start the last flight remains open.

Credit to nim for T11, Kieran for the original files and opening inputs, and BBMaths for the pickup cuboid idea. This check uses the calculator, Rocq and existing records. It adds no game replay or supplied setup.

## Why adding another flight did not help

Think of the *last* moment Mario gets off the ground or bounces. Whether that happened on the first descent or after ten relaunches, he still needs a floor at that moment. For a short flight we can trace the landing backwards and look for that floor. Longer flights ask him to start too far beyond the rail, or keep steering when the airborne timer would already switch him into freefall.

The [inverse calculator](../instrumentation/fast-reset/t11_arrival.cpp) asks for this landing immediately before the next grounded slide. It allows all four landing quarters, with or without a prior rebound. The normal on 1033 has Y about 0.971, below the flat-bounce threshold. A fresh bounce does **not** have to be spent before getting here.

| Property at touchdown | Inclusive interval |
|---|---|
| X | 680.3255615234375 to 680.3568115234375 |
| Y after snap | −2348.819091796875 |
| Z | −5775.45703125 to −5775.39453125 |
| Positive incoming speed | +268 to +269 |
| Facing | −13936 to −13600 |
| Horizontal velocity | The speed times the two direction entries for that facing |
| Stored slide yaw and camera | Unrestricted |

That covers 66,177 binary32 positions, 32,769 speeds and 337 integer facings. It includes all 16 facings in the direction bin from −13872 through −13857. Only some of those states have a known continuation. An independent [last-movement check](../proofs/ClockLanding.v) examines the short approach in that narrower heading bin.

| Air movements from the last lift | [Computed check](../instrumentation/fast-reset/t11-arrival.txt) | What fails |
|---|---|---|
| 1–9 after a ground departure | 144 combinations of duration, landing quarter and depth | 158 boxes still allow a drop. None has a support in the right place before it. |
| 1–9 after a rebound | 1,440 combinations, allowing every upward speed from 0 to 37.5 | No sufficiently flat surface intersects any of the 310 remaining boxes. |
| 10–36 | 448 coarse cases. Split seven into 11 heading ranges each, for 525 evaluations. | Nine movements before landing, every remaining box requires 2X − Z ≥ 10588.2265625. |
| 37 or more | Four landing quarters and four depths | The last seven movements would all be at terminal fall with the airborne timer past 30. No predecessor survives all the floor checks. |

The counts refer to intervals in a calculation. In particular, several boxes can describe one possible moment. The [log](../instrumentation/fast-reset/t11-arrival.txt) includes the enclosing X/Y/Z ranges before the support test. Each actual intersection uses the individual boxes inside that range.

## Where the longer approach runs out of room

Use P = 2X − Z, so a larger value means farther east or farther toward the outside rail. As on the [earlier 1510 investigation](twin1510.md), the largest P at a live static floor query in the relevant height band is bounded by 9984. The calculator bounds the output of **any nonempty wall probe** by 10550 in that band, including multiple simultaneous hits. The upper interval endpoints are 10549.568 for radius 50 and 10535.976 for radius 24. The band from Y −3900 to +700 covers the support and wall probes over these 36 movements.

Counting backwards, use index 36 at the start of the last nine movements. The partial landing movement is already in that calculation. An earlier origin requires at least four more quarters. [RailCut.v](../proofs/RailCut.v) checks the following implication on both JP and US data. Assume P > 10550 at index 36. Each earlier uncorrected air quarter with index k adds at least (739 − 8k)/4 to P when reversed. By index n the cumulative gain is at least (n − 36)(1198 − 8n)/8 for 36 ≤ n ≤ 144.

* At every possible last wall hit, P would already have to be greater than 10550. A nonempty probe cannot put Mario there.
* At a possible last lift, n is at least 40. P would have to exceed 10940. Even a body push followed by a ground quarter with a generous allowance of 130 units per axis adds at most 390 to 10550. A live floor alone gives less, even allowing for truncation to integer coordinates.

The Rocq implication covers facing −14000 through −13600, a sector of 401 integers. **The full exclusion covers only the 337 integers above.** Rocq checks the JP and US direction tables, speed and turn bounds, binary32 horizontal additions, and the resulting barrier using the existing static support proof. The nine-movement calculation, wall bound, short and terminal cases are separate calculator results. There is no whole-game reachability theorem here.

## Why the earlier descent still gets through

The [archived two-reset route](twin-cuboids.md) has the **same facing** of −13863. It lands on 1510, leaves on the first ground quarter and reaches 1033 on air movement 2, quarter 1. Its landing is (691.209106, −2347.314453, −5777.877441) at +301.093201. The inverse test recovers its earlier takeoff and the actual 1510 support. This checks that the calculation can keep a known short connection. The archived route itself starts with supplied motion.

Look at the last uncorrected air quarter in that comparison. Subtract the quarter's velocity to get the point needed before moving. Measure the signed distance there from wall 1034. The wall responds within 50 units when Mario is at the archived height of −2369.000244.

| Wanted landing | Previous X | Previous Z | Distance from 1034 |
|---|---:|---:|---:|
| Archived point, +301.093201 | 764.310 | −5795.831 | 50.0004 |
| New center, +301.093201 | 753.442 | −5793.379 | 42.6405 |
| New center, +268.25 | 745.468 | −5791.421 | 37.1005 |

The archived line barely clears that distance test. At the new center, copying its timing and speed would put the previous point about 7.36 units into the wall response. Slowing to +268.25 increases that difference to about 12.90. This comparison explains why translating the recorded line is difficult. The other heights, wall responses and timings are covered separately in the inverse calculation.

Two further checks use the 16 facings from −13872 to −13857.

* [Change the position](../instrumentation/fast-reset/t11-near.txt). Center a square on X 680.3411865234375, Z −5775.42578125, extending **four units in each direction**. Allow the complete height range of the 45 integer floor columns on 1033, from −2350.212646484375 to −2347.42578125, throughout the square. At +268 to +269 the same exclusion holds. The nine-movement lower bound is 10866.71484375. A different ordinary landing on 1033 at these speeds and facings would need to move **more than four units along at least one horizontal axis**. This is a lower bound on the required change. No working distance has been found.
* [Change the speed](../instrumentation/fast-reset/t11-fast.txt). On the original small patch, the same inverse calculation fails at +300 through +302, with a nine-movement bound of 11179.53466796875. This additional test uses the calculator for the direction inequality at higher speeds. It checks all contributing direction entries against speed endpoints 262 and 407, with slack above 8.60. The +268 to +269 Rocq theorem is unchanged. No inference is made about the speed gap between these two tests.

## What became of the 571 projected starts?

We reran the [flight census](t11-census.md) at +268.246 or faster, just below the 100-speed program. The [27 original groups](../instrumentation/fast-reset/flight-268246-original.csv) and [544 additional groups](../instrumentation/fast-reset/flight-268246-extra.csv) include a hypothetical switch into sliding. They pool positions and velocity ranges from the [earlier projections](t11-reopen.md). They do not establish that a player can make that switch.

| Forward test at facing −13863 | Original | Additional | Total |
|---|---:|---:|---:|
| Possible takeoff | 27 | 544 | 571 |
| Possible intermediate landing | 9 | 91 | 100 |
| Possible immediate relaunch | 6 | 68 | 74 |
| Nearby support | 6 | 68 | 74 |
| Remote support | 6 | 65 | 71 |
| Second flight overlaps patch in the pooled test | 6 | 49 | 55 |

Groups 1136, 1148 and 1149, all starting on 1504, join the 52 kept at +270.480. Nearby and remote support overlap. The pooled direct test leaves one original and eleven additional groups, all already excluded by the [finer direct check at +246.806](t11-census.md#how-much-changes-if-we-ask-for-much-less-speed).

The forward run imposes a **minimum** speed. The reverse run requires a **particular interval**. None of the 55 can deliver the 100-speed program through the modeled last flight. A higher-speed overlap could still call for a different check. Likewise the +268.246 forward run says nothing by itself about the +268.195435 finish. The reverse exclusion covers that speed independently.

[Actual JP histories](t11-rails-jp.md) still put the best observed grounded butt slide on 1033 at +100.152588. The fast 982 return gets +272.949371 nearby in freefall below the rail. Pressing Z reaches 1033 at zero speed. No controller-only history in those comparisons supplies the joint landing.

## Movement limits

The inverse test accepts any earlier history provided its last lift is either a normal supported ground departure with zero vertical speed or a live flat-floor rebound with upward velocity at most 37.5. A launch needs a drop greater than 100 on its last ground quarter. We allow support directly before that quarter, or before a body correction that permits remote sliding. Landing on 1033 can snap upward by as much as 79.02. The calculation also checks that no post-landing body probe can bring in an otherwise different landing.

The uninterrupted airborne butt slide uses ordinary in-bounds high-speed steering, 36 to 512 forward speed, up to 513 yaw units of turn per movement, gain at most 0.16 and loss at most 2.86. Vertical speed falls by 4 per movement to −75. The [inverse wall and floor logic](../instrumentation/fast-reset/twin1510.cpp) includes overlapping triangles, changes of floor, earlier floor skips, body pushes and a final collision superseded by landing. **There is no total correction budget on this incoming flight.** The 116-unit limit belongs to a separate later finish.

A canceled or missing quarter, out-of-bounds movement, a different action, an unexpected vertical impulse, an airborne timer reset without such a lift, a timer wrap, or a dynamic support is outside this calculation. A direct transition to the first grounded slide from another action is a separate question. No new A press or game change is used.

## A possible exception at seven movements

**Freefall has its own collision rule.** In `mario_step.c`, when the lower probe alone hits a wall and the action asks for a ledge grab, a failed grab returns `AIR_STEP_NONE` before the usual head-on test. Freefall requests that check. Airborne butt slide does not.

The [separate freefall calculator](../instrumentation/fast-reset/t11_fall.cpp) compares two ways to handle the lower probe. Keep the ordinary upper hit test. First use slide-style rejection for the lower hit. Then allow every lower-only grab to fail, even where a real grab might succeed. In both passes start with a supported drop over 100, zero initial vertical velocity and up to (269 + 2.86n + 1)/4 + 0.05 units along each axis on the last ground quarter before wall corrections, where n is the number of freefall movements. The largest allowance is about 72.555 units. Require uninterrupted freefall through touchdown on the small patch with +268 to +269 and facing −13872 to −13857.

Freefall keeps facing fixed. The earlier stick inputs can contribute up to 10 units per movement sideways. At touchdown the required slide vector is aligned with facing, so the final freefall input must give zero sideways movement. See the [landing action check](t11-clock-link.md) for the rest of the handoff. The calculator grants the subsequent change into sliding and does not require a camera history.

| [Bounded freefall check](../instrumentation/fast-reset/t11-fall.txt) | 1–6 movements | 7 movements |
|---|---|---|
| For comparison, reject lower hits as in airborne slide | No support overlap | No support overlap |
| Allow lower-only hits to continue freefall | No support overlap | 17 possible departure boxes, 966 intersections with support tiles on 1507 and 1508 |

All intersections use **air movement 7, quarter 4**, in the landing depth bin 0 to 14. The departure height is contained in [−2270.55, −2264.76] and the fall over the seven complete movements is about 84. These are overlapping boxes. They do not show a feasible drop, a particular wall contact, a failed grab or a controller input. Other freefall origins, different vertical speeds, mixed actions and longer freefalls remain open. In particular, freefall has no 30-movement cutoff. The projection calculation in the log is conditional on the earlier cut being reached, which has not been shown for freefall.

The 966 intersections overlap **25,941 distinct support columns** where the triangle contains the integer X/Z point, its actual binary32 height lies in the proposed box and the static floor query at that height returns the same support. On 1507 there are 17,225 columns with X from 1698 to 1834 and Z from −6241 to −5731. On 1508 there are 8,716 with X from 1680 to 1834 and Z from −5754 to −5600. These are enclosing ranges. They do not imply that every X/Z combination works.

The next test is to keep each of these columns together with the required heading and an actual drop of more than 100 on that same quarter. At a lower-only collision with nonpositive vertical speed, keep the net horizontal push from all wall contacts. The grab fails if the push has positive dot product with velocity. Otherwise check the floor at the corrected position minus 60 times the horizontal wall normal, using a query 160 above Mario. More than 100 units of height there would force a grab and interrupt this path. The pooled calculation cannot decide either test.

## Reproduction

Run from the PSS proof project in Ubuntu. Give the census fresh output names if they already exist. The generated table inputs contain no emulator state.

~~~bash
node instrumentation/fast-reset/t11_static.js
f=instrumentation/fast-reset
g++ -std=c++17 -O2 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
    "$f/t11_arrival.cpp" -o build/t11-static/t11_arrival
(
    cd build/t11-static
    ./t11_arrival > ../arrival-check.txt
    ./t11_arrival --near > ../near-check.txt
    ./t11_arrival --high > ../fast-check.txt
)
for name in arrival near fast
do
    diff -u "$f/t11-$name.txt" "build/$name-check.txt"
done
g++ -std=c++17 -O2 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
    "$f/t11_fall.cpp" -o build/t11-static/t11_fall
(cd build/t11-static && ./t11_fall > ../fall-check.txt)
diff -u "$f/t11-fall.txt" build/fall-check.txt
g++ -std=c++17 -O3 -DRAIL_SUPPORT_TILE=64 -ffp-contract=off -fopenmp \
    -Ibuild/t11-static -I"$f" "$f/flight_census.cpp" -o build/t11-static/flight64
(
    cd build/t11-static
    ./flight64 ../../instrumentation/fast-reset/reopen-fine105.txt ../r268-original.csv 268246 0 1
    ./flight64 ../../instrumentation/fast-reset/reopen-extra105.txt ../r268-extra.csv 268246 0 1
)
for name in original extra
do
    diff -u "$f/flight-268246-$name.csv" "build/r268-$name.csv"
done
python3 -B "$f/flight_census_check.py" --goal 268246 --lower --prices 268246 \
    --original "$f/flight-268246-original.csv" --extra "$f/flight-268246-extra.csv"
bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/RailCut.vo
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
    --build-timeout 1500 --assumption-timeout 1500 PSS.Proofs.RailCut rail_cut_checked
~~~

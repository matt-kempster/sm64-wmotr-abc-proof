# What can Mario reach before the last six movements?

For the ordinary freefall into the cheap landing on 1033, **16 or more
movements put Mario too far from any possible earlier wall or takeoff**.
The calculation covers the case where Mario has already fallen long enough
to reach terminal speed. For 8 to 15 movements, the forward test follows
overlapping regions from the edge instead.

The target is the [small patch on 1033](t11-arrival.md) with incoming speed
+268 to +269, facing −13872 to −13857 and aligned velocity on arrival.
The [first pass](t11-join.md) kept 134 timings and depths out of 288.
Here a timing specifies a flight duration, the quarter of the last movement
when Mario lands and a range of heights before the landing snap.
The 25-movement row represents 25 or more **for the last six movements**.
Gravity has already reached its −75 cap by then. We handle the earlier part
of those longer flights below.

## A common limit on the longer falls

Picture a diagonal line across the slide. Use P = 2X − Z as a way to
measure which side Mario is on. Going one unit east adds two to P. Going
one unit in the positive Z direction removes one. At this heading,
even steering as hard as possible costs Mario more than 139 of P every
quarter he spends moving freely in the air.

1. At the start of the last six movements, all 80 surviving cases of length
   16 and up need **P above 10126** and feet Y at least −2145. The calculator
   gets these requirements from the [backward boxes](../instrumentation/fast-reset/t11-six.csv).
2. Going back up to 26 more movements, neither the feet nor a wall probe
   can get above +700. Even with 32 full movements of descent at 75,
   adding 150 for the highest probe to the arrival height gives less
   than +202. The lowest probe is 30 above the feet, so we only need
   wall heights −2115 to +700.
3. Every nonempty wall check in that interval puts Mario at P at most
   10120.913 for radius 50 or 10088.952 for radius 24. This includes the
   checks before movement and every permitted list of simultaneous hits.
   If there were a last hit before the six remaining movements, Mario
   would need *more* than 10126 right after that hit. Each earlier
   uncorrected quarter adds another 139 to the requirement.
4. With no such hit, even going back just four quarters already needs
   P greater than 10682. The [existing mesh proof](../proofs/TwinApproach.v)
   puts the support query at P at most 9984 here. We allow the last ground
   step to add as much as 130 on either axis, including truncation. Even a
   preceding body correction at P = 10126 would only get to 10516.
   This excludes the supported release for lengths 16 through 31.
5. For lengths 32 and up we can stop after those 26 earlier movements.
   The 104 quarters would require P greater than 24582.
   In bounds, |X| and |Z| cannot exceed 8192, so **P cannot exceed 24576**.
   We never need to assume a ground speed for a hypothetical much earlier
   start.

[FreeRail.v](../proofs/FreeRail.v) checks the quarter cost and its
accumulation for JP and US. It uses the direction entries from the game,
binary32 motion and the existing high positive speed update. The last
32 movements use the high-speed branch with incoming forward speeds
36 through 512, ordinary stick strengths, fixed facing and no wind.
The arbitrary-direction lateral component can reach ten units.
The last six boxes and the wall maxima are calculator checks. The proof
does not convert an arbitrary game execution into this movement history.

## The shorter flights

The forward calculator starts at the possible ground exits, before the
first airborne body checks. It keeps both horizontal components of each
possible position and the height together. Within each 16-unit horizontal
cell it encloses the positions in one box. A case that still overlaps
a backward box is checked again from the original exits with four-unit cells.
Either grid may admit extra motion. Every wall list remains available,
even if an actual grab or head-on hit would stop the flight. At the start
of the last six movements at least one forward and backward box must
share a point in all three coordinates. The reported gap uses the largest
separating axis of each pair and takes the minimum over pairs.

| Movements | Cases entering this check | Still overlapping |
| --- | ---: | ---: |
| 8 | 3 | 1 |
| 9 | 8 | 6 |
| 10 | 8 | 2 |
| 11–15 | 35 | 0 |
| 16–25 or more | 80 | 0 |
| Total | 134 | 9 |

The [nine overlaps](../instrumentation/fast-reset/t11-forward-band.txt)
come from a generous last ground step that can point in any direction.
On movement 8 only quarter 4 remains, with 0–14 depth. On movement 9,
quarters 1–3 still overlap at 0–14 and quarters 2–4 at 14–50. On movement
10, only quarters 1 and 2 overlap at 14–50. The closest separated pair
on the shorter falls still differs by more than 3.23 units along at least
one axis. These counts are one check of the same timing rows as the
[whole-flight reverse test](t11-sweep.md). Check the [last ground
step](t11-sources.md) before interpreting any overlap as possible.

## Can a different angle on the last ground step save it?

The [direct test](../instrumentation/fast-reset/t11_forward_join.cpp)
starts again from every permitted post-ground exit, including angles
that would require Mario to slide completely sideways or backwards.
Each horizontal component of the intended last ground quarter can range
as far as (269 + 2.86n + 1) / (4 × 0.98) + 0.05 in either direction,
where n is the number of freefall updates. The game copies both ground
velocity components before limiting stored slide speed to 100. The bound
uses the **uncapped** speed and also allows for 0.98 landing friction.
No fixed angle between the ground vector and Mario’s facing is required.
The first freefall update then recalculates horizontal motion from facing,
speed and stick input. The ten-unit sideways allowance applies after that
transition.

We compare the entire path against the unsnapped landing. Here the
backward boxes serve only to label the seven previously surviving cases.
The direct calculation gives Mario permission to continue after every
wall hit, ledge test or landing while keeping the freefall motion.
It counts every possible wall correction in order. A 128-entry scratch
array was too small for one region at 15 movements. When that happens,
the calculator now splits the longest axis of the input box in two,
checks both halves and retains both sets of results. No combination is
discarded because the array filled up.

The [direct results](../instrumentation/fast-reset/t11-forward-join.txt)
give zero overlaps in all 54 cases from 8 through 15, including the seven
that appeared possible in the backward calculation. Even the closest
pair of boxes differs by more than 3.64 units on at least one axis.
For the other 80 cases, [reversing only the last six movements](t11-sweep.md)
with every bonk and failed grab permitted yields the same high-band boxes.
The result therefore does not hinge on any particular grab.

The check assumes ordinary in-bounds quarters and a continuous zero-initial-
vertical-speed freefall. It does not cover a different landing region,
a turn during another action, canceled movement or an earlier bounce that
changes the initial vertical velocity. No game state was supplied and no
emulator was used.

## Reproduction

Run `bash pipeline/check-t11-freefall.sh --sweep` in the PSS project.
The [forward pass](../instrumentation/fast-reset/t11_forward_band.cpp)
reads `post.csv` from the enclosing ground steps and `t11-six.csv` from
the backward test. The grid pass uses the ordered wall routines from the
[seven-movement study](t11-forward.md). A retained box can contain points that no input history could produce.

The selected PSS discipline audit compiled the capstone with the
established memory limit, checked the four standard foundations of
`free_rail_checked`, and found all 251 modules integrated. Reproduce with

~~~bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
    --build-timeout 1500 --assumption-timeout 1500 PSS.Proofs.FreeRail free_rail_checked
~~~

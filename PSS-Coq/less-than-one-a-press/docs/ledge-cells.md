# Could an ordinary drop lead to a charging-rail grab?

**The calculator excludes one family on both walls.** Suppose the climb stays on the low road for two successive supports, then loses the road in a ground quarter-step. Let each of those last two horizontal moves change each integer coordinate by at most **38**. For the grounded wall and height conditions below, the scan finds **zero** such drops near the eight rail grabs. This also covers delayed grabs. Mario can travel as far as **424 cells on either axis** from the final road support to his corrected feet at the grab.

The weak link is getting *off* the ground. A wall can give Mario the right height difference for the ledge test. But the ground checks tend to push Mario back from the exact strip where he would need to leave the road. At radius 38, the calculator still allows 3,811 potential drop cells. It then asks which of 8,732 neighboring last supports can actually come out of the preceding pair of wall tests. None can.

This is a finite **calculator exclusion**. [ClimbLedge](../proofs/ClimbLedge.v) certifies two local probe geometries in Rocq. It does not certify this sweep. The result assumes a height limit on the two previous supports, so it cannot by itself establish an unrestricted uphill ceiling. No controller state has been supplied.

A [second calculation](ledge-flight.md) raises the allowed height to 850 above the room and still rules out such a drop from the two record heights. It also connects the earlier supports to specific drop cells and measures the horizontal distance those moves would require.

## What a route must do to fall within the exclusion

All distances below use integer X and Z queries, each truncated toward zero. A radius of 38 is a square, so changing both X and Z by 38 is allowed. Distances include wall pushes. They measure neither forward speed nor the intended velocity before a collision.

1. **Older support A.** Start on a static nonrail, nondeath floor in PSS at its returned height, at or below Y −3877.9145. This is the [conditional climb bound](climb-barrier.md). The lowest eligible height in this region is about −4082.483. The scan checks this against its lower working limit of −4172.
2. **Last support B.** Within 38 of A, Mario must reach another such support at or below the same height limit. The position of B must be an output of the pair of grounded wall calls at A's height. We allow either order, including the order used by the geometry poll at the beginning of an update. We then use the floor height at B. The poll alone would leave Y unchanged, so this case applies to that poll if Y is aligned at B when the drop starts. Shared-edge source cells are included even if another floor takes priority.
3. **Drop D.** Within 38 of B, a ground quarter at B's height must leave the ground because the returned floor is more than 100 below Mario. The radius-24 pass at Y + 30 precedes the radius-50 pass at Y + 60. Only the death plane 1653 survives the floor and height check here.
4. **Rail grab G.** The corrected foot cell immediately before the special ledge probe is at most 424 from B. The scan contains X [−7484, −5087] and Z [−4330, −1265]. The corrected foot cell for any of these grabs lies in X [−7021, −5549], Z [−3856, −1777], leaving at least 462 cells to each edge. Thus B may be 424 cells away and A and D can still be another 38 from B in any direction. A bound of 362 from B to G fits with 62 cells to spare.

Equivalently, if the distance is known from **D** instead, a bound of **386** from D to G is sufficient because we have to include both earlier squares. The same widths also work when measuring to the *intended* air point, whose enclosure is X [−7021, −5549], Z [−3822, −1727]. The shifted ledge probe is a third, distinct point. The exclusion already holds at D, before any later air motion. It requires no bound on the number of airborne updates, vertical speed after D or intermediate route between D and G, provided the endpoints and assumptions above hold.

The scan assumes ordinary static PSS collision in the unwrapped level, with the game’s normal single-precision operations, no dynamic collision altering the calls, no shell floor and no camera query. An earlier launch elsewhere, a support that does not equal Mario’s Y, a larger displacement, a previous contact on a rail, an action that bypasses the grounded wall checks or an airborne transition without the ground drop can escape this argument.

## Where the exclusion ends

| Radius | D after floor and drop tests | D after wall tests | B candidates | B after earlier walls | Remaining D |
| --- | ---: | ---: | ---: | ---: | ---: |
| 26 | 91,936 | 500 | 1,165 | 0 | 0 |
| 38 | 135,432 | 3,811 | 8,732 | 0 | 0 |
| 39 | 139,087 | 4,215 | 9,549 | 29 | 30 |

These counts cover the entire scan before checking the flight. At **39** the empty-set argument ends. In the short approach with an intended air point within 39 of D, only **east 983** (220 probe cells over the death plane) and **east 984** (229 over the road) survive. That is a limit of the filter. No controller route or minimum feasible travel distance follows from a surviving box.

The 29 remaining B cells lie in X [−5765, −5755], Z [−2982, −2940]. The two short approaches require an earlier Y in [−3885.335, −3877.970]. Running with `--radius 39` and a separate CSV path gives the following bounds on the surviving `chain` rows.

| Rail | Lower wall | Corrected foot X | Corrected foot Z | Probe X | Probe Z |
| --- | --- | --- | --- | --- | --- |
| 983 | 924 | −5612 to −5583 | −2962 to −2839 | −5670 to −5641 | −2975 to −2852 |
| 984 | 1066 | −5809 to −5778 | −2998 to −2872 | −5751 to −5720 | −2984 to −2858 |

## What still looks possible if we relax the history?

The [cuboid table](../instrumentation/fast-reset/ledge_cells.csv) uses radius **26** for the shorter comparisons below. Each entry here counts distinct integer ledge probe cells, grouped by whether the corrected foot lookup selected the road or the death plane. Read `1100 / 124` as 1,100 road-side cells and 124 death-plane cells. A single probe cell can appear in both categories. These are upper counts of geometric candidates.

| Rail | Air only | Add height cap | Nearby support | Drop floor only | Add drop wall checks | Include prior wall checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| East 981 | 1100 / 124 | 1100 / 124 | 1100 / 0 | 823 / 98 | 111 / 0 | 0 / 0 |
| East 982 | 100 / 1228 | 100 / 1228 | 97 / 0 | 100 / 736 | 0 / 81 | 0 / 0 |
| East 983 | 105 / 1372 | 105 / 1370 | 105 / 0 | 105 / 663 | 0 / 114 | 0 / 0 |
| East 984 | 1385 / 211 | 989 / 211 | 919 / 0 | 650 / 0 | 134 / 0 | 0 / 0 |
| West 1125 | 207 / 2440 | 0 / 1663 | 0 / 0 | 0 / 46 | 0 / 0 | 0 / 0 |
| West 1131 | 146 / 1710 | 146 / 1710 | 133 / 0 | 122 / 981 | 0 / 72 | 0 / 0 |
| West 1132 | 2499 / 212 | 207 / 212 | 207 / 0 | 202 / 193 | 0 / 0 | 0 / 0 |
| West 1133 | 1280 / 85 | 1280 / 85 | 1277 / 0 | 1018 / 76 | 143 / 0 | 0 / 0 |

* `air` allows any descending contact passing the wall and floor screens. The previous Y columns allow a decline of 0 to 18.751 in one quarter, covering vertical velocity from −75 to 0. This only labels the preceding Y in the first column. The geometric bounds on contact X, Y and Z cover the entire grab height interval.
* `cap` also bounds the preceding Y by −3877.9145. The remaining columns branch from here.
* `near` asks if the preceding Y could be a nonrail, nondeath support within 26 of the intended air cell. This is a separate test. It permits an action that becomes airborne without the >100 drop.
* `drop` asks instead for a drop cell D within 26 of the intended air cell and a support B within 26 of D, with B's height carried into the first descending quarter. `ground` adds the ordered wall tests at D. `chain` adds the earlier support and wall tests at B. The table uses the **short** approach. The wider delayed-grab conclusion above follows separately from the empty ground history.

Rows with a blank `foot_floor` enclose each group. Other rows split it by first floor, chosen wall and simultaneous lower contact count. `possible_contacts` is the union in that group. `support_y` is the floor under the corrected feet at G, `air_y` is the current Y, `previous_y` is the previous air-quarter height, and `grab_y` is the returned ledge height. `clearance` measures Y above the foot floor. The columns for X and Z are integer cells. In the negative quadrant, a cell numbered n encloses coordinates from n − 1 through n. Bounds are rounded outward. A cuboid can contain holes, and its extremes need not occur together.

For example, capped east 981 can use contacts including 783, 784 or 1067 on the road side with at most 3.633 units of clearance. East 982 instead retains 768, 770 or 784 with at most 3.126. On west 1133 the list includes 767, 772, 785 and 1130 with at most 3.280. Both floor-pair projections from [ClimbLedge](../proofs/ClimbLedge.v) survive the basic screen. A passing cell still needs an eligible action, velocity opposing the correction and an actual controller path.

## How the calculator keeps the boxes conservative

* **Static level and floors.** The [reader](wall_geometry.py) compares the generated JP and US level initializers. The [same floor arithmetic as the rail scan](rail-tube.md) evaluates all 346,181 target triangle-cell pairs, counting shared edges separately. It also scans competing floors at both the corrected feet and the shifted probe. The first acceptable floor wins in decreasing order of first-vertex Y, with insertion order breaking ties. Every passing floor cell lies in a partition containing its triangle. At these negative heights, the threshold for height F is query Y strictly above `ceil(binary32(F − 78)) − 1`. A later floor can win only while all earlier thresholds fail. A foot floor requires Y above F. A ledge requires selection at Y + 160 and a rise greater than 100. Closing the strict upper endpoint only enlarges the result. The eight rail heights bound every relevant contact Y inside [−4172, −3737]. No intervening ceiling reaches the band.
* **Intended points and contacts.** The calculator traverses the full wall partition, including its 50-unit insertion buffer. It allows every wall with a compatible height. Even before selecting a wall subset, each potential push can cost 100 times the absolute normal component plus 0.002 for rounding. The coarse partition test grants 102 per wall and the cell test grants an extra cell for truncation. No 26- or 38-unit limit is applied to a push from the intended position. An air grab requires the radius-50 wall check at +150 to miss and the radius-50 check at +30 to hit. Every compatible nonempty subset of lower walls is considered. They all test the same input point. Add every push and use the last of the first four reported walls for the 60-unit probe shift. The largest surviving correction is 101 cells per axis in the air screen. That number describes the outer boxes only.
* **Whole-cell rounding.** The candidate walls are vertical. Use the projected coordinate −Z or X as in the game. Each projected triangle has a vertical edge of height at least 102, an abscissa span below 9000 and a height span below 8000. Beyond the vertical edge its own sign rejects. One unit past the opposite tip, the two other signed determinants together violate the tests by at least 102. Each has less than 40 units of error from binary32 products and differences in this region, so a one-cell margin encloses both ends. For each signed test of the form `(Y1 − Y) A ≤ (W1 − W) B`, bound the rounded right product at both cell edges. Use one additional binary32 neighbor before division and 0.001 for rounding Y1 − Y. Outward bounds keep possible hits. Inward bounds eliminate a missed contact only when a wall is unavoidable for the entire relevant subinterval. This matters at the endcap walls 767 and 768. A sole endcap hit can appear to work until the adjacent wall is tested at the height required by that output.
* **Correction arithmetic.** For a wall plane, bound the offset at the cell center plus the two half-width contributions and 0.004 for rounding. The two products are each within 0.0005, their sum within another 0.001 and adding the plane constant within another 0.002. For a hit subset, take the affine image under the sum of pushes. Expand its X and Z bounds by 0.005 per wall, covering those offset errors, the radius subtraction, multiplication and coordinate accumulation. Intersect with each possible corrected integer cell before shifting by the rounded 60-times-normal product. Widen by 0.001 for the final subtraction. The scan keeps every integer probe cell intersecting these boxes.
* **Grounded predecessors.** Each square uses the minimum and maximum eligible support Y over the entire square, allowing even gaps between floors. For a ground quarter, keep every possible final upper-pass output. When that pass misses, retain a possible earlier lower-pass output or an unchanged point where both can miss. For B, also allow the reversed order by keeping every possible lower output. The test relaxes correlations between consecutive passes and gives the input to a final hit every possible location. It does not require a single admissible controller vector to produce them all. Dropping that requirement can admit extra candidates.

Run from the PSS project with NumPy and SciPy available.

```powershell
python -B instrumentation/fast-reset/ledge_cells.py --radius 26 --csv instrumentation/fast-reset/ledge_cells.csv
python -B instrumentation/fast-reset/ledge_cells.py --radius 38
python -B instrumentation/fast-reset/ledge_cells.py --radius 39
```

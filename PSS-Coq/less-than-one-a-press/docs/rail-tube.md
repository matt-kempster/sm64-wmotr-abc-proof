# Can one grounded step take Mario onto either rail?

Imagine Mario partway through the return with his feet on the road. How far would the next floor lookup have to move to accept a higher rail with **no extra height**? The [calculator](../instrumentation/fast-reset/rail_tube.py) gives **at least 132 cells on the right (east)** or **139 on the left (west)**. The east charging face 982 itself needs **153**.

These are distances between two integer floor queries, including all wall corrections. For example, a change of 30 in X and 40 in Z counts as 40. This is neither Mario’s speed nor the total distance he has climbed. A ground movement can issue four quarter-step queries. Use the previous support for each comparison.

## The scope of the exclusion

* Start on any upward static face **outside** the eight rails below, at a returned floor height in [−8192, −3877.9145]. The upper endpoint is the [conditional HillRoute ceiling](climb-barrier.md). The calculation also applies to a lower start independently of how Mario got there. To apply it to an intermediate quarter, check its actual starting height.
* Give the next query any integer X and Z in a square of radius r around the old integer cell, with both queries within ±8192. Let the Y sent to the new lookup equal the old returned height plus the reported change in query Y. Keep the query Y within ±8192.
* Check all new rail cells that pass the triangle edge tests. Ignore floor priority, positioning relative to the wall, the incoming velocity and which action issues the request. This gives Mario every favorable floor pair within that box. A failure rules out the whole box. A passing pair still needs a movement that actually selects those floors.

| Rail | Least r with a passing pair at zero lift | Minimum extra Y at r ≤ 26 | Minimum extra Y at r ≤ 129 |
| --- | ---: | ---: | ---: |
| East 981, 983, 984 | 132 | 18.461914 | 0.356201 |
| East 982 | 153 | 20.635010 | 4.147461 |
| West 1131 | 139 | 18.506104 | 1.342529 |
| West 1133 | 154 | 18.968994 | 3.509766 |
| West 1132 | No width suffices | 18.505859 | 10.923584 |
| West 1125 | No width suffices | Only the death plane lies close enough | 11.933838 |

Values are rounded to six decimals. At radius 26 the apparent source for 1125 would need 4325.000244 extra Y. It has no use for an ordinary climb. Both 1125 and 1132 start at Y −3788, already too high for a ground lookup anywhere at or below the stated ceiling.

The exact widths are minima **for this floor-pair calculation**. They do not prove a reachable launch or an unrestricted height limit. In particular, a ledge grab makes its own floor request 160 units higher. An airborne approach, a different previous support or an earlier departure above the ceiling needs its own analysis.

## How the boxes were checked

The [mesh reader](wall_geometry.py) compares both generated JP and US collision initializers and decodes 1,126 static triangles. The eight rails come from [ClimbRoad](../proofs/ClimbRoad.v). The returned height differs from the projected plane by at most 0.125 on a passing upward cell by [RoadPoll.heights](../proofs/RoadPoll.v). Thus the previous face must have a vertex at or below −3878. There are 52 possible previous faces after removing the eight rails. [RailBands](../proofs/RailBands.v) certifies the first method on JP and US with a minimum extra query height of 0.026 at radius 129 and 10.7 at radius 26. The second method gives the tighter numbers in the table by calculator. No new game state was supplied.

1. **Entire triangles.** Compare all 416 ordered face pairs. Extend [RiseToRail](../proofs/RiseToRail.v) with more separating directions. For a linear function `f = pX + 10000Y + qZ`, subtract the maximum on the old triangle from the minimum on the new one. Both extrema occur at vertices. Deduct `r (|p| + |q|)` and divide by 10000 to bound the height difference from below. Also compare the lowest new vertex to the old height ceiling plus 0.125. Take the strongest of these bounds for each pair. Subtract 0.25 for the two plane errors and 79.02 for the [floor acceptance allowance](../proofs/Headroom.v). At r ≤ 129 even the weakest pair still needs **0.026** of extra query height. This part uses rational arithmetic.
2. **Integer cells.** Across the eight rails there are 346,181 triangle and cell combinations, counting shared edges separately. Recompute floor height at every passing integer cell using the game’s binary32 order. For target height F, the acceptance comparison requires the truncated query Y to be at least `ceil(binary32(F − 78))`. All targets have a negative threshold. The first passing Y is the binary32 value just above that integer minus one. For each target cell, take the highest allowed old floor in its entire square and subtract it from this first passing Y. The smallest result across the target gives the minimum change in query Y. This threshold can only decrease as r grows. Check both the first passing width and the preceding width, or exclude all widths by comparing the best possible target threshold to the starting ceiling.

Run from the PSS project with NumPy and SciPy installed.

```powershell
python -B instrumentation/fast-reset/rail_tube.py
```

The script also prints the results at radii 50 and 100, the margins around the first passing widths, and the limiting pairs for the rational check. It compares the integer results to the rational lower bounds. No emulator, replay file or controller history is required for this static calculation.

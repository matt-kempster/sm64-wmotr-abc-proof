# A cheaper uninterrupted 1042 → 1189 pickup

**The game supplies both turns, the launch at +329.107208 and the box-star pickup.** The speed at the pair is 0.788818 below the earlier [prepared 1042 line](../late-1042/README.md). This is a prepared JP replay with A held across the warp. nim identified T11. Kieran developed the reference recordings.

[Refinement](refined.md) lowers the launch to +329.102448 on a nearby prepared line. An interval check bounds the remaining improvement under the stated road assumptions.

## Setup and result

Follow the [angle controller route](../incoming-1189/README.md) from the window approach until sample 3698. The controller puts Mario at (1471.727783, −2280.373779, −5399.064941), signed speed +289.823303 and yaw −10199. The experiment supplies a different starting position, speed and facing **once before 1042**. The floor, action history and camera are retained. The next seven inputs use neutral stick and inherited A. There are no changes during or after the turn.

| Sample | Event | X | Z | Speed | Facing |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3698 | Supplied, Y = −2281.94067 | 1576.04602 | −5506.25195 | +336.107208 | −9790 |
| 3699 | Reflection on 1042 | 1311.272461 | −5312.516602 | −335.107208 | −8418 |
| 3702 | 1190 then three 1189 pushes | 1847.945557 | −5889.219727 | +332.107208 | −13232 |
| 3705 | Fourth quarter, 903 and 1034 | 919.005432 | −5600.270020 | +329.107208 | −13232 |

The [new stick sequence](finish.csv) lands on 1033 two updates later. The [verifier](verify.py) checks the target box's reaction at offset 60, its child at 69 and Mario's use of that exact child at 172. See the [observations](observations.csv). Only 0.005432 X units separate the corrected position from the X = 919 edge.

The search worked backward from the paired query to the radius-50 line of 1189, varied the discrete facing and adjusted the speed to fit the travel time. It then solved for a point on the 1042 line, shifted the preceding position along the wall to correct the error and tested the turn forward with the [static movement filter](../late-1042/search/README.md). The replay is the check of the chosen result. The search does not establish optimality.

## Can the controller reach the position before the turn?

Yes. The [1508 approach](approach1508.csv) continues the east charge at 3585 and uses a neutral stick after 3627. At sample 3691 the controller puts Mario on 1508 at (1839.480347, −2261.216553, −5685.488770). The observed motion is −291.788788 at yaw −28995, moving toward positive X and Z. **Keeping the position**, supply +337.474121 at yaw −9823. This requires 45.685333 more speed magnitude and a change of travel direction about 74.7 degrees. A facing change alone would have a different meaning because the speed changes sign.

Mario then takes eight neutral updates with A inherited. He hits 1042 at 3693, turns off 1190 and 1189 at 3696 and launches at **+329.474121** at 3699. The [second finish](finish1508.csv) lands on 1033 at +2, breaks the box at +59 and picks up its child at +174. See the [observed states](observations1508.csv). There are no position changes or further interventions.

The verifier also runs five comparisons from the same sample 3691. None gives the paired launch in those eight updates.

| Change | First contact |
| --- | --- |
| None | 1186 at +4 |
| Signed speed only, +337.474121 | 1191 at +2 |
| Facing only, −9823 | 1190 at +1 |
| Increase magnitude with original sign and direction | 1186 at +4 |
| Use the desired travel direction with original signed speed, facing 22945 | 1041 at +3, also touching 1042 that update |

This last case gets to the wall one update late. The smaller intervention in the [near route](../alternate-1042/README.md) is after 1042, where 21.584 more speed magnitude and about 21.34 degrees of turn suffice.

## What the slower launches require

The [direct-turn proof](../../docs/transport-1042.md#why-the-low-speed-finish-does-not-fit-the-direct-turn) separates motion perpendicular to 1189 from motion along it. The verifier checks that the +329.107208 example fits the travel inequalities for both legs using exact rational witnesses in the relaxed model. It does not assign a 1510 starting floor to the final quarter of this faster control.

[The lower-speed finishes](../alternate-1042/README.md) at controller positions use a different intervention. They change speed and facing **after** 1042. Doing that breaks the continuity of the first leg, so the direct calculation does not exclude them.

## Reproduce

From the workspace root, use the [guide's PowerShell variables](../../docs/guide.md).

```powershell
& $python -B "$pss/instrumentation/direct-1042/verify.py" $movie
```

The optional [inverse search](search.cpp) uses the same local `surfaces` file as the [previous static filter](../late-1042/search/README.md). In Ubuntu-24.04, from the workspace root after generating that file, run

```bash
pss=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
dir=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$pss/instrumentation/direct-1042/search.cpp" -o "$dir/direct1042"
cd "$dir"
./direct1042 1042 | grep '^12000 ' | tail -1
./direct1042 fixed1508
```

The first command after compilation and changing directory reports the best full 12-quarter result in the search. The second scans the retained controller position with a speed spacing of 1/256 and one representative of each sampled combination of direction-table indices. Neither the approximate landing screen nor these finite grids establish a minimum.

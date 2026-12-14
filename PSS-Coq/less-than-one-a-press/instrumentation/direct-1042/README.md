# A cheaper uninterrupted 1042 → 1189 pickup

**The game supplies both turns, the launch at +329.107208 and the box-star pickup.** The speed at the pair is 0.788818 below the earlier [prepared 1042 line](../late-1042/README.md). This is a prepared JP replay with A held across the warp. nim identified T11. Kieran developed the reference recordings.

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

## What the slower launches require

The [direct-turn proof](../../docs/transport-1042.md#why-the-low-speed-finish-does-not-fit-the-direct-turn) separates motion perpendicular to 1189 from motion along it. The verifier checks that the +329.107208 example fits the travel inequalities for both legs using exact rational witnesses in the relaxed model. It does not assign a 1510 starting floor to the final quarter of this faster control.

[The lower-speed finishes](../alternate-1042/README.md) at controller positions use a different intervention. They change speed and facing **after** 1042. Doing that breaks the continuity of the first leg, so the direct calculation does not exclude them.

## Reproduce

From the workspace root, use the [guide's PowerShell variables](../../docs/guide.md).

```powershell
& $python -B "$pss/instrumentation/direct-1042/verify.py" $movie
```

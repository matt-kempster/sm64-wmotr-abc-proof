# The even-yaw approach to 1189

**All 255 prepared positions can finish with A inherited.** This extends the [original launch check](../incoming-1189/README.md#getting-the-right-direction-from-1041) through use of the box’s own star. Getting the right motion from floor 982 remains open. nim identified T11 and Kieran developed the reference movies.

## What works after the approach

[finishes.py](finishes.py) goes through the ordinary window entry and floor 982 buildup to the rear checkpoint at sample 3614. For a diagnostic trial it then supplies XYZ, supporting floor and height, signed speed −314.2113037109375 and facing −7554, retaining the camera and action history. The [510 rows](finishes.csv) list the stored positions for both A histories. Each preparation is followed by five neutral updates and the same fixed finish inputs. The first 58 sticks of the earlier matched finish were adjusted for this camera.

| Event | A held before entry | A up throughout |
| --- | --- | --- |
| One update after placement | 1189 at +313.211304, yaw −14096 | Same |
| Four updates later | 903 then 1034 at +309.211304 | Same |
| Launch +2 | Land on 1033 | Same |
| Launch +38 → +39 | Vertical velocity +37.5 → +33.5 | +37.5 → +9.375 |
| Launch +61, +70, +173 | Break the box, see its child, use that child in action 0x1904 | Box remains intact through +173 |

The held-A trials give 255 pickups in 255 preparations with no new A press. All 255 A-up trials land. The missed finishes apply to this continuation only.

## Are the integer X coordinates good targets?

A controller approach has to arrive somewhere the game can actually put Mario. The [reverse calculation](reverse.py) tests the particular X/Z pairs in the CSV. It checks 606 static wall candidates, requiring the last reflection to send Mario outward from X ≥ 620 at a plane distance of 49–51, with upper wall query height from −2500 to −1700 and nine units of slack along the projected wall span. Assume a straight deceleration exit at yaw −7554 with unit losses, floor normal Y from 0.97 to 1 and at most one unit of displacement error per axis. Only the 1041/1045 plane two updates earlier survives, and only for integer X from 1759 through 1776.

For the tighter check, require an ordinary departure within 0.01 of plane distance 50, followed by eight ground quarter steps without corrections. Each quarter starts on a projected static floor of the given grade whose vertex height range overlaps [−3000, −1400]. Reverse both rounded binary32 additions using the stored normals and test floor membership. **None of the 255 points fits.** The closest is X = 1769, Z = −5631.623535. Its implied departure at (1355.809204, −5165.780762) misses the plane-distance target by 0.079213. This is a distance residual at the earlier wall, not a tolerance on T11 itself.

As positive controls, the [upper preparation](../incoming-1189/observations.csv) at (1769.071899, −5631.665527) and the [1041 preparation](../feed-1041/observations.csv) at (1769.071655, −5631.665527) both reverse to their recorded departures. The residuals are 0.000214 and 0.000024. Thus the nearby fractional coordinates matter. Intervening pushes, different departure mechanisms, altered speed or other actions can fall outside these tests.

These are JP replay and local geometry checks outside the Rocq theorem. From the workspace root, use the [replay guide](../../docs/guide.md) variables and the [local surface dump](../late-1042/search/README.md).

```powershell
& $python -B "$pss/instrumentation/even-1189/finishes.py" $movie
python -B "$pss/instrumentation/even-1189/reverse.py" build/pss-tyler/corner-study/surfaces
```

# Can a final turn feed one of the 255 exact starts before 1189?

**Wall 1194 is on the wrong side.** The [even controller route](compareEven.md) turns there and gets very close in position five updates later. If Mario already had facing −7554 and negative speed when he left 1194, he would be traveling away from the needed positions. This rules out simply changing that bounce to the final facing. An intervening change of direction still matters.

On the plane shared by 1193 and 1194 the signed distance is

    −0.12356436997652054 X + 0.9923365116119385 Z + 6794.91943359375.

Every [saved inherited-A start](../even-1189/finishes.csv) has distance at least 866.297779. Allowing a departure distance as high as 51 still leaves 815.297779 to gain. At negative speed and yaw −7554 the direction is (+0.663564146, −0.748119354). Its projection on the plane normal is **−0.824379**. Every unit of straight travel increases the deficit. A departure with a different heading or another push falls outside this argument.

## Other last reflections

The [reverse check](last758.py) extends the [earlier single-wall calculation](../even-1189/README.md#are-the-integer-x-coordinates-good-targets) to simultaneous wall contacts at the turn. Start from the 255 exact X/Z pairs at −314.2113037109375 and yaw −7554. Count completed quarter-steps backward from the position before the next update. A normal final-quarter turn can be zero, four, eight or twelve quarters back. No point has a supported fourteen-quarter straight continuation backward.

| Quarters back | Targets still supported | Upper contacts after horizontal checks | Smallest gap in required foot height |
| ---: | ---: | --- | ---: |
| 0 | 255 | 87 double hits on 1189 and 1190, X 1854–1940 | 135.7475 |
| 4 | 252 | None | — |
| 8 | 251 | 91 double hits on 1041 and 1045, X 1769–1860 except 1828 | 47.4694 |
| 12 | 74 | None | — |

X in this table is the saved target coordinate. A shared contact requires the upper query to touch both projected triangles along their common edge. At zero quarters the incoming motion would be +314.211304 at yaw −14096. At eight quarters it would be +316.211304 at yaw −20470. The check allows a lower query first and tests the possible previous floor heights. Neither family reaches that edge at the required height.

**The fractional positions nearby still work.** Reversing the two [upper](../incoming-1189/observations.csv) and [1041](../feed-1041/observations.csv) preparations at Z −5631.66552734375 admits both recorded turns on 1041. The respective X values are 1769.0718994140625 and 1769.0716552734375. Those are useful targets for a controller search. Neither preparation proves controller access.

## Limits and reproduction

This is a finite calculator result outside Rocq. It requires a normal last upper-query turn at the end of a ground update and no later contact, steering, air, interrupted quarter or extra displacement before the exact target. It uses the [static road and query assumptions](../before-1190/reverse.py) including local floor grades 0.97–1, query Y between −2500 and −1800, both radii, and a single shared center within each query. Travel uses binary32 quarter rounding and unit deceleration. The screen checks projected floor support and may allow multiple floors. Nearby coordinates, different speeds and later movement transitions remain open.

From the workspace with the [guide variables](../../docs/guide.md) and the [JP surfaces file](../late-1042/search/README.md), run

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/last758.py"
~~~

# Can the uphill slide turn into a ledge grab?

**The usual sliding actions are stuck on the road as long as their corrected floor queries stay on it.** Even if Mario has already entered airborne butt slide, a last-second switch to freefall through its timer needs a much lower floor than the road nearby. The best place to look for an exception is where a correction could leave the road and select the death plane.

The [calculator](../instrumentation/fast-reset/ledge_departure.py) works backward from the eight possible rail tops on the two sides. It reads both generated maps and evaluates whole triangles. It uses no supplied Mario positions or controller recordings. The conclusions here do not require the proposed 709-unit ceiling.

## 1. Can a grounded action generate freefall?

Mario has two chances for an ordinary drop. At the start of the update, a new floor **more than 100 units below his feet** sets `INPUT_OFF_FLOOR`. A moving action can also get `GROUND_STEP_LEFT_GROUND` from a quarter-step on a drop of more than 100. The two tests use different positions.

Take any of the 29 road faces 1389, 1404–1430 and 1585 as the previous support. These span the long straight and the bend on both sides. Start with Y at the previous returned floor height. Allow the new floor to be **any** of the 465 upward static triangles in PSS other than death planes 1652 and 1653. The calculator checks all 13,485 ordered pairs, including floor switches.

| Maximum change on each horizontal axis | Upper bound on downward floor change |
| ---: | ---: |
| 26 | 11.175 |
| 129 | 37.188 |
| 258 | 70.061 |
| 287 | 77.907 |
| 368 | 99.824 |
| 600 | 156.139 |

The rows round upward. The horizontal changes are measured between **integer floor query cells**, after wall pushes. Count from the last cell that actually supplied Mario’s current Y. For instance, if the geometry refresh shifts the cell by at most 129 on each axis without moving Y, and the first quarter moves it by another 129, the 258 row covers both. After a successful grounded snap, start counting again. A canceled step that leaves Y unchanged does not give a new origin.

* **At 368 cells or less**, neither ordinary drop test can succeed against any of those 465 floors. The estimate first passes 100 at radius 369. That says where this bound stops working. It does not exhibit a drop.
* **At 287 or less**, if the corrected query lies inside any of the 29 road projections, that road passes the floor height test. Reverse the pair to bound the uphill difference by 77.907 too. Truncating the old negative Y toward zero helps, and the difference from the 78-unit threshold exceeds binary32 roundoff. Every road face sorts ahead of the death planes by first-vertex Y. This assumes the normal static floor list, traversal and edge checks. It still leaves queries *outside* the road projections to investigate.
* **At 600 or less**, even the separate check for climbing *down* a ledge cannot see the required drop of more than 160 onto a live floor. Here the bound must include the additional wall correction of that check. This check normally runs at the end of walking, which the slope can interrupt much earlier.

### How the comparison works

For any integers `a,b,c` with `b > 0`, set `L = aX + bY + cZ`. On a triangle the extreme values occur at vertices. With an allowed cell change of `r` on each axis, the drop between the two ideal planes is bounded by

```
(max L on the old triangle − min L on the new triangle + r (|a| + |c|)) / b.
```

Choose the smallest bound from the road face normals and the vertical axis. Discard horizontally separated bounding boxes first. This needs only integer arithmetic and exact fractions. Add 1/8 at each end for the returned floor heights, using the [RoadPoll.heights](../proofs/RoadPoll.v) bound for a passing integer cell. The pair enumeration is calculator evidence. It does not certify the engine’s floor selection.

### Why B, crouching or C-up cannot simply turn these into a jump

At radius 368, give the new floor an extra 80 units of allowed rise for the 78-unit test, truncation and both plane errors. Only 61 candidate surfaces remain. Their binary32 Y normals range from 0.9777934 to 0.9994436. On dry slide terrain all are below the 0.9998477 threshold for *both* slippery floor and slope. They also clear the very-steep-floor test in the landing handler. This is the missing link between a floor change and what the input can do.

The following traces the ordinary game handlers with no fresh A press, no object interaction, damage, water, camera-only floor, external displacement or other interruption. Assume the floor queries meet the conditions above and Mario is on dry PSS terrain.

| Candidate | What gets in the way |
| --- | --- |
| Stomach slide or dive slide | The slide flag blocks the B rollout. Slowing down cannot trigger the ordinary stop on a slope. A drop would give freefall, but the live-floor bound prevents the drop. |
| Butt slide | The jump needs a fresh A press. The drop exit would be airborne butt slide, which skips the ledge test. Slippery wall contact keeps the slide rather than producing the ordinary ground bonk. |
| Walking, crawling, turning, moving punch | The slide check fires before the walk can dive or punch and before held A can turn the moving punch into a jump kick. Stationary punch goes through common exits first. If that selects walking, walking checks the same slide input. |
| Crouch slide | The slide input selects butt slide before B could select slide kick. |
| Freefall landing or ordinary jump landing | The landing handler checks the slope before the off-floor exit. This is the remote-sliding quirk. On a road-height start no large drop exists for the newly selected slide. An already elevated start needs separate analysis. |
| Braking with B, first-person deceleration | First-person input can defer the slope check. The ground-step drop still fails. Braking into moving punch checks the slope before kicking, even on the same update. Releasing the first-person condition restores the early slide check in deceleration. |
| Jump kick, dive, forward or backward rollout already in the air | The handler passes zero flags to the air step. None can catch a ledge directly. Jump kick normally lands in freefall **land**, which checks sliding on the next update. |
| Wall kick or wall knockback | The wall-kick transition needs a fresh A press. The ordinary air knockback step has no ledge check. |

For an existing unheld butt or stomach slide, these conditions can be reused for any number of updates **provided** the corrected queries keep giving suitable live support and each new starting support stays in the 29-face set. This is conditional. We have not shown every controller history stays there. In particular, a higher rail selected directly would already change the problem. See the [separate direct-rail check](rail-tube.md) for the assumptions needed to exclude that.

## 2. Can a timer change the action just before contact?

The ledge check requires nonpositive vertical velocity, a lower wall without an upper wall, room above the road and a rail top more than 100 above the corrected feet. The hand query is 60 units along the opposite wall normal. [ClimbLedge](../proofs/ClimbLedge.v) shows why the road clearance can be only a few units.

The airborne handlers that explicitly enable ledge checks are jump, double jump, freefall, held jump, held freefall, side flip, wall kick, long jump, water jump and top-of-pole jump. Ordinary unheld PSS movement without a new A press makes **freefall** the useful one. A fresh B or Z in freefall selects dive or ground pound before its ledge check.

Airborne butt slide and slide kick can change to freefall before moving, but only after their timer exceeds 30 and their feet exceed the polled floor by **more than 500**. An immediate landing and relaunch restarts the timer. The first slide-kick bounce also resets its timer. A butt-slide bounce stays in the same airborne action.

For a timer conversion, let `n` count updates from the conversion to the grab **including both**, with `n = 1` if they occur together. Grant a total fall of up to `76 n`, allowing ordinary terminal speed −75 with rounding room. Let `Zpoll` be the integer floor cell for that conversion and `Zhand` the integer **ledge** cell, including the 60-unit offset. In these minimum requirements, positive numbers mean Mario needs that much net progress uphill between those queries.

| Rail | Same update | Two updates | Three | Four | Five | Six |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| East 981 or 982 | 4,267 | 3,467 | 2,667 | 1,867 | 1,067 | 267 |
| East 983 or 984 | 3,749 | 2,949 | 2,149 | 1,349 | 549 | — |
| West 1131 or 1133 | 3,935 | 3,135 | 2,335 | 1,535 | 735 | — |
| West 1125 or 1132 | 3,320 | 2,520 | 1,720 | 920 | 120 | — |

A dash means the inequality gives no positive minimum. For example, even allowing **900 cells** of combined net displacement, a live-floor timer conversion cannot feed any of the eight rails in four updates or fewer. These are needed displacements, not attainable speeds.

The calculation uses the support `1000 Y + 95 Z`. Every live floor vertex in PSS is at least −4,202,910. The maximum over the eight rail targets is −3,995,295. Write `T` for the finer maximum over a particular rail. Allow one unit for the two plane errors and floating comparisons together. The two strict action checks then require

```
95 (Zpoll − Zhand) > 1000 (599 − 76 n) − T − 4,202,910.
```

As before, the death plane is outside this test. The table also does not address a very early switch to freefall or an unusual event that loses more vertical height than the ordinary allowance.

## What remains worth checking?

Look for a first corrected query **outside** the road union, especially where two rail triangles meet. It would need to select a sufficiently low floor, avoid a blocked step and still return within reach of the rail. A stomach-slide departure would be especially useful because it can set freefall directly. Finding an outside cell alone would establish none of these follow-up conditions.

## Reproduce

From the PSS project directory, run the following with Python 3. Omit the optional source directory to run just the geometry and timer calculations.

```text
python -B instrumentation/fast-reset/ledge_departure.py --game ../../../reference-sm64-decomp/src/game
```

The optional inventory checks literal call flags and timer guards in `mario_actions_airborne.c`. The action discussion also uses `mario.c`, `mario_step.c`, `mario_actions_moving.c`, `mario_actions_object.c`, `mario_actions_stationary.c` and the floor selection routines in `surface_load.c` and `surface_collision.c`. This source review and calculator do not execute a controller route.

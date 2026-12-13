# How much speed must survive the finish-room turn?

For the ordinary uphill road, **384.845 on the update that crosses out of the finish room** is a useful screening threshold for the prepared wall-1186 approach. It assumes an uninterrupted decelerating action from the chute mouth, one unit of speed lost per update, and no extra horizontal travel beyond the nominal speed budget. Kieran’s recorded buildup crosses at **377.082** on US sample 2017. A faster turn alone faces a significant distance deficit under these conditions.

## Road length

Measure distance horizontally, ignoring the climb. Starting anywhere on the chute mouth at Z = 4067, consider paths that cross these sections of the road or its rails in order, then reach (2050, −4647.66943) in X/Z. The [mesh and speed checker](budget.py) intersects upward-facing triangles at the indicated sections and rounds their limits outward.

| Section | Road and rail interval | Relaxed constraint |
| --- | ---: | ---: |
| Z = −1778 | X from −6869 to −5742.97 | X ≤ −5740 |
| X = −4000 | Z from −4821.54 to −3567.04 | Z ≤ −3560 |
| X = −2000 | Z from −4221.19 to −3028.03 | Z ≥ −4225 |
| X = 0 | Z from −6860.17 to −5641.59 | Z ≤ −5640 |

The shortest path through these relaxed sections is 15,170.7566 units long. It starts at X = −5740 and touches each listed limit. To check the minimum, project each path segment onto the corresponding direction of this proposed path. The start X drops out of the sum. Moving any intermediate crossing into its permitted half-line can only increase the sum of projections. This gives a lower bound even for routes with curved segments.

## What deceleration allows

The game reduces the magnitude of forward speed by one before moving and can flip its sign after the wall check. The ordinary ground step scales nominal horizontal travel by the floor normal’s Y component. Counting the entire mouth-crossing update and ignoring slope losses favors the return. To finish with exactly 343.845 in magnitude after N such updates, nominal travel is N × 343.845 + N × (N − 1) / 2. With 41 updates that gives 14,917.645 units. It takes at least 42 updates, with speed 384.845 on the first one. [Deceleration](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L420) · [Ground step](../../../../../reference-sm64-decomp/src/game/mario_step.c#L321)

Kieran’s measured 377.082 mouth crossing leaves only 34 full updates at or above 343.845. Together they allow 12,259.805 units, short by 2,910.952. The fractional part of Kieran’s original speed also differs from the target, so this comparison allows ending slightly faster.

At the first bend, Z = −1778, the remaining distance is at least 9,325.7566. Counting the full crossing update again, 26 updates give 9,264.970 and 27 give 9,634.815. A route that turns around partway along the chute can use **369.845 at the first bend** as a second screening threshold under the same conditions. Kieran reached the bend at 361.082 on US sample 2033.

Even with perfect alignment throughout Kieran’s 19 freefall updates, the backward flight from −401.375 costs at least about 0.85 per update. It leaves at most 385.225 on landing. Allow a single flat backward walking update costing 1.1 and just one decelerating update to reach the mouth. Even this optimistic case has at most 383.125 at the crossing, for 14,545.002 nominal units and a 625.75-unit deficit. [Air movement](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L216) · [Walking](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L434)

## Controller check

The [JP turn sweep](budget-turn.py) starts with Kieran’s original speed-buildup inputs through zero-based index 1986, then uses an A-released flight landing at −385.173. In the workspace the movie variant named `exact-incoming-room.m64` has this same initial section. The sweep varied the neutral delay, the walking angle, and C-up timing over 3,465 input combinations. Of these, 699 crossed the mouth in the decelerating action within the test window. The largest speed magnitude there was 377.073. The highest among those reaching Z ≤ −1778 within 25 more updates was 361.073. Different input combinations can produce the same route.

The bound concerns the specified approach to 1186. A shortcut across the selected road sections, a faster charge, a different movement action, a wall push supplying extra net travel, or a different T11 approach would require a separate calculation. The prepared line through 1186, 1041 and 1189 remains a conditional route.

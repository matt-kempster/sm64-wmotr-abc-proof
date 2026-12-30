# Can we reproduce the exact three-move setup on 1541?

**None of the six supplied heights has an ordinary wall-free predecessor in this check.** Mario can land and relaunch in the [JP test](direct_tail_jp.md) if his bounce has already been used. Supplying that flag leaves the clock and Y unchanged. A real rebound makes both of those details important.

I fixed the [test pose](direct_tail_jp.py) just before movement 31 at X 2181.14306640625, Z −2227.62353515625, +295 speed, −23584 facing, vertical velocity −75, timer 30 and one bounce spent. Each of the six launch heights gives a separate exact Y after 30 ordinary movements without a rebound. I then allowed **any starting position** for a flight that includes the rebound and reaches the same pose. The earlier launch doesn't have to be on 1597.

## From a cuboid down to individual cells

With zero vertical speed at takeoff, a rebound on movement *i* leaves +2*i* vertical speed, capped at +37.5. To be back at −75 after movement 30 requires *i* from 1 to 7. The [calculator](spentExact.js) reads all 1,126 generated JP faces and uses the normal threshold from the airborne action. It checks the exact binary32 height at integer floor queries and rounds Y again on every quarter. At fixed X the resulting Y is monotone in Z, so binary searches find the full matching interval before the point-in-triangle test. This grants every qualifying face even when another floor might be selected first.

For the first height, Y −1719.66748046875, only three cells survive. A positive integer pair (X, Z) includes the full unit square starting there.

| Bounce movement | Floor | Integer X, Z | Rebound Y | Obstruction before the test pose |
|---:|---:|---:|---:|---|
| 2 | 1606 | 4419, 6567 | −439.667511 | At least 190.99 units short in Z |
| 5 | 1549 | 2070, 5591 | −790.667419 | At least 2010.31 units too far west |
| 6 | 1552 | 2264, 4648 | −909.667480 | At least 1924.02 units too far west |

Across all six heights, **19** movement, floor and cell combinations survived the Y check. Of those, 17 failed even when each movement could independently choose any heading and speed within its remaining budget. The test allows 513 yaw units of turn, 0.16 speed gain or 2.86 loss per movement and 0.01 horizontal error per axis per full movement. It uses the JP sine table.

* **1602 at (4399, 6147)** survives those separate axis checks. To move in the needed direction, Mario must both slow down and turn. For each of thirteen weights, the calculator maximizes speed loss plus the weighted absolute turn across all 4,096 stick directions. The maximum over stick magnitude is at zero or full input. This uses the [ordinary speed and turn bounds](../../proofs/Rebound14.v), allowing 1.354 base loss and 1.01 yaw rounding. Applying the resulting limits backward leaves more than 122 units missing in the projection 0.22 X − Z.
* **1599 at (5057, 5800)** needs the rebound on the very first air movement. Reverse any of the four quarters and Mario would have to take off over continuous road. The preceding ground support may be up to 131 integer coordinates away on each axis and differ by one unit from takeoff height. The road rises at most 50.798 above the possible takeoff Y, too little for the floor query to ignore it. The largest possible drop is 53.365, short of the required drop over 100.

This is a calculator result. It assumes a fresh airborne butt slide, ordinary positive-speed steering, no timer wrap, no intervening action or horizontal correction, ordinary gravity and static road selection. The 1599 check uses the stated ground-support bounds. A slightly different Y, timer or landing can admit different cells. The [wider search](spent1541.md) addresses the landing region. The exact test stops before the local relaunch and makes no claim about a pickup.

From the PSS proof directory run

```sh
node instrumentation/fast-reset/spentExact.js
```

The final line should read `height matches 19 axis survivors 2 unresolved 0`.

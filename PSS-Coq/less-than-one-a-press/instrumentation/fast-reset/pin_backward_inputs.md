# The backward arrival on floor 1541

The replay gets Mario to the projected point exactly. **The proposed turn is nearly a U-turn.** At sample 3704 his facing is −27107 but his signed speed is −284.689056. He is moving at (+146.734, +243.961) in X and Z. The [calculator](pin_return_archive.cpp) had granted immediate positive braking and a new facing of −24640. That changes the facing by just 2,467 units. It also reverses the speed, changing his intended direction of travel by 30,301 units, about 166.45° before the sine lookup. After the lookup, the target velocity at equal magnitude is (−200.067, −202.537), a turn of 166.38°. The replay supplies neither change.

## Controller history

Use Kieran’s opening through 3584 from the usual castle setup and PSS window warp. The [replay](pin_backward_inputs.py) uses only controller inputs in PSS, checks that there is no new A press, and restores whole checkpoints for each comparison. Both inherited A and A up gave these results.

Archive 3106/18433 means [drop survey](turn_before_drop.py) row 3094, plus 12 for the batch label. Its 42 polls follow [batch10-6917](heading_replays.py) with the stick changed to (−49, −94) on 3602 and (−56, −123) on 3626. Use C-up with (−56, −127) on 3627, then (0, −120) without C-up on 3628 and center. The ten turns are 770 → 779 → 770 → 785 → 1140 → 1009 → 1203 → 1193 → 1186 → 1050.

| Sample | What happened | Speed | Facing | Floor |
|---|---|---:|---:|---:|
| 3694 | 1186 turns Mario toward 1050 | +294.689056 | −5539 | 1621 |
| 3699 | 1050 turns him backward | −289.689056 | −27107 | 1584 |
| 3701 | Enters the straight road | −287.689056 | −27107 | 1541 |
| 3704 | X 2237.839844, Y −1866.377319, Z −2022.569824 | −284.689056 | −27107 | 1541 |
| 3705 | Falls, both first-person indicators still set | −283.689056 | −27107 | 1652 |
| 3706 | Camera request and first-person input clear | −281.339050 | −27107 | 1652 |

In the game’s `act_decelerating`, the tests for steering and ordinary movement transitions sit inside a check that first-person input is absent. Mario continues to lose one unit of speed magnitude per grounded update. After 1050 there is no further wall contact before freefall.

## Can a controller turn Mario in time?

Counts are per A history. Each of [30 movement sequences](controller_transitions.py) was tested starting on every update from 3620 through 3706, then the original controls resumed through 3713 or level exit.

* All 2,310 trials started on 3628–3704 matched the exact sample-3704 state, kept both indicators set through 3705 and reproduced the drop. All 30 on 3705 reproduced it too.
* Of 240 earlier trials on 3620–3627, 12 entered braking. None reached 1220 or 1541 grounded during the comparison.
* On each of 3699 and 3701–3705, all 256 combinations of B, Z, L, R and the four C buttons at six sticks gave the original movement and action on that poll. That is 9,216 trials. On 3706 the same comparison produced 768 dives, 384 ground pounds and 384 freefalls. No trial gave positive speed on that poll.

## Earlier braking and a real sign change

On 3627, substitute Z and C-up for C-up alone and center on 3628. For each A history, 65,311 of the 65,536 raw stick pairs left Mario braking on 3628. All started faster than 280 backward. Facing ranged from −5459 to −4446 across 127 distinct values. Keeping the stick centered gave no positive braking update. Every one ended in braking stop, without reaching floor 1220 or 1541.

The closest approach during that brake used (−127, −57) on 3627. Mario reached floor 1429 at −322.298462 on 3657, still 6,631.35 horizontal units from (1480, −2786.16). On 3658 he hit 1212 and stopped. The same 30 movement sequences started on 3650 through 3660 gave 330 alternatives per A history. None reached the two target floors grounded through 3713.

One alternative **does reverse the speed sign**. Press Z and C-up with (−35, −104) on 3656, center on 3657 and press B with (−120, 0) on 3658. Mario enters butt slide and the signed speed field still says −314.054. But the wall encounter has already left his X/Z velocity at (+40.342, +80.452), magnitude 90. On 3659 with center, the camera request clears and Mario shows **+89.160**. This sequence recovers steering at too little speed for the proposed turn. Both A histories agree.

## Could another wall reverse the sign?

This is a finite heading calculation. It uses the [JP and US level geometry and angle tables](../../docs/charge_sites.py). An ordinary slippery-wall reflection sets facing to twice the wall angle minus the old facing, wrapped to signed 16 bits. It also negates speed. Starting odd, Mario’s yaw stays odd under these reflections. That rules out exact −24640, but nearby odd headings use the same sine and cosine.

For any of the 16 headings from −24640 to −24625, a single turn from −27107 needs a normal at +6895…+6902 or −25873…−25866. None of the 606 static wall triangles qualify. Walls 1197 and 1198 get closest at −24355, still 270 units outside the range.

For longer sequences, include every wall whose X/Z bounding rectangle meets a square centered on sample 3704. Allow every ordering, repeated walls, and even glancing contacts. Starting with negative speed requires an odd number of reflections to finish positive. The calculator tracks every resulting yaw at each length.

| Square half-width | Walls | First odd length reaching the bin | At most this speed from −284.689056 |
|---:|---:|---:|---:|
| 2,000 | 62 | 135 | +149.689056 |
| 2,500 | 112 | 23 | +261.689056 |

The long wait follows directly from the wall angles. Reduce the normals modulo 16384. In the smaller square the offsets are 0, 10, 61 and 102. The larger square adds 326, 346, 590 and 600. After an odd number of reflections, the yaw is 27107 plus twice an alternating sum of those offsets, modulo 32768. It needs a correction of +13789 to +13804, or a larger one in the opposite direction. Even giving every positive term the largest offset and every negative term zero, 133 turns in the first square provide at most 134 × 102 = 13668. In the larger square 21 turns provide at most 22 × 600 = 13200.

These speed limits assume uninterrupted ordinary deceleration, with at most one sign-changing reflection per update. They grant a turn every update and ignore travel time between walls. Neither number describes a playable route. This excludes a quick local series of ordinary turns into that one heading range while keeping +281.5. A different incoming heading before 1050, a different charge or an action change remains open.

## Reproduce

From the workspace root with the existing JP runtime and opening, run

~~~powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$p/instrumentation/fast-reset/pin_backward_inputs.py" build/pss-tyler/into1044/fast44.m64 --menu --buttons --angles --brakes --last-brake
~~~

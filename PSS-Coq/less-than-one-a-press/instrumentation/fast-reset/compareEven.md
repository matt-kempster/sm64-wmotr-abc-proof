# Why changing the last landing stick did not close the even-yaw gap

**Wall 758 erases the sideways difference.** Two JP controller runs leave the rear wall 51.926 units apart on 3608. One gets four pushes from 758 on 3614, the other three. Both end that update on 782 at X −5895, Z 3863.36328125 with speed −370.2113037109375 and yaw zero. Both then turn on 1135 → 1008 → 1199 → 1194. They reach the same old point on 1508, 1.124839 units from the nearest [prepared pickup](../even-1189/README.md). Facing is still −24158, a difference of 16,604 units from −7554.

Use the [turn inputs](../incoming-1189/inputs.csv) with these three changes. Keep A held before the castle window warp or up throughout. Kieran supplied the opening. nim identified T11.

| Run | 3602 | 3603 | C-up on 3607 | X on 3608 |
| --- | --- | --- | --- | ---: |
| Earlier even line | (−75, −74) | (11, −98) | (−42, −17) | −5848.650 |
| Row 3950 | (16, −74) | (−119, −95) | (19, −85) | −5796.724 |

The [paired test](compareEven.py) measured the speed change on each air poll on a stick grid starting at −128 with spacing three. It kept one stick per cost, replayed candidates together and required the exact landing speed −378.3113098144531. The original and matching pairs made 17 trials before varying C-up. Using representatives per predicted walking bin gave 3,985 distinct JP release states with inherited A.

The [ground calculator](../../docs/wall-ground.js) projected 3,022 of these to exactly −314.2113037109375 on 3670. Of those, 2,198 reached floor 1508. All 2,198 differed in at least one of X, Y, Z, speed, facing or floor on each update from 3609 through 3613. On 3614 those six quantities became identical across the group and stayed that way through 3670. This says nothing about unrecorded state or changing actions. The best angle outside that group was +8602 on floor 1480, still 16,156 yaw units off and over 2,920 horizontal units from the nearest of the 255.

JP reproduced both illustrated runs and the angle comparison with each A history. We tested the unchanged schedule and the [30 movement alternatives](controller_transitions.py) at 3607, 3608, 3665, 3669 and 3670 on each. No exact-speed position in these 930 trials improved the distance. None gave the paired contact at T11 through 3679 or earlier area exit. No speed, position or angle was supplied. Other releases and later steering remain open.

From the workspace with the [guide variables](../../docs/guide.md) and [calculator data](../../docs/bidirectional.md), run `& $python -B "$pss/instrumentation/fast-reset/compareEven.py" $movie`. The controller archive, projections and trial results are in `build/pss-tyler/compareEven`.

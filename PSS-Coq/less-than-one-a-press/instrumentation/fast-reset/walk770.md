# Selecting −5720 with the controller on the west side

**The exact heading works through all eight turns at a later time and lower speed.** On 3618 the fast44 walk still faces +8192 at X −7536, Z 5788.836. The controller sets −5720 on 3627 and keeps it into deceleration on 3628. The [faster prepared departure](link1198.md) instead starts on 1410 facing −5720 on 3618 at −371.393738. Matching that state remains open.

**[Earlier charge follow-up](heading3618.md).** Rows 4949 and 14966 now reach the same heading on 3618 using a different approach to 982 and the original peak speed 13 samples earlier. The samples below refer to the original charge.

The [calculator](walk770.cjs) checks the [side tables](side1198.md) for −5720. Of 27 entries and 156 delayed rows at that exact heading, six delayed rows match **770 → 779 → 770 → 1130 → 1139 → 997 → 1198 → 1191** with the exact eight outgoing facings of row 48. Within 70 ground movements we require these as the first eight turns, then two movements without a turn for the comparison on 1508.

The [JP check](walk770.py) starts from the ordinary window warp after the prepared castle approach, using Kieran’s opening and the floor 982 charge. It confirms the following delayed rows in both A histories. No new A press occurs. Follow side through 3622 with the indicated changes on 3602 and 3603. Tap C-up on the last listed stick, use (0, −120) on 3628, then center.

| Row | 3602, 3603 | 3623 through 3627 |
| --- | --- | --- |
| 3 | unchanged | (−115, 19), (−44, 81), (−45, −128), (−28, −113), (−43, −126) |
| 4949 | unchanged | (−115, 19), (−44, 81), (−43, −126), (−43, −115), (−43, −126) |
| 14966 | (−127, 84), (44, 85) | (−115, 19), (−64, −128), (−58, −126), (−65, −126), (−53, −124) |

* **3** keeps yaw −5720 onto floor 1410 at X −5895.444, Z 2619.991, speed −356.783844 on 3632. It turns on 770 one update later. The fourth turn goes to 1128.
* **4949** reaches yaw −5720 at −361.783844 walking and then −360.783844 on 778. It turns on 770 at Z 2547.756 on 3632, thirteen updates later than row 48. The two subsequent crossings each take six movements where row 48 needed five. It leaves 1191 at −300.783844 on 3688, yaw −28856. Two updates later it is 167.754 XZ units from the row 48 target.
* **14966** leaves 1191 at −297.389618 on 3689 with yaw −28856. On 3691 it has −295.389618 on 1508 at X 1867.805, Z −5653.521. This is 20.301812 XZ units from the target. None of these controller continuations reaches nim’s T11 pair through 3709 or the first departure from deceleration.

## One remaining intervention on 14966

Starting at the actual 3691 arrival, test negative speeds of magnitude 312…320 by 1/128 and yaw −7552…−7104 by 16. Require an immediate 1189 turn, then a drop with both 903 and 1034 or 1038 among the same movement’s pushes and X ≥ 919 within five movements. The calculator gives 19 candidates out of 29,725. This is a movement-level filter. JP confirms the first candidate.

**Supply −316.4140625 and yaw −7312 together after 3691.** That requires 21.024445 more speed magnitude and 21,544 yaw units. The 1189 turn leaves +315.4140625 at −14338. The pair follows on 3696 at +311.4140625. Shift the 5057 ending 16 samples later, using (72, 80) on 3699 and (69, 83) on 3704. Inherited A gives the box on 3757, child on 3766 and pickup on 3869. A up reaches 1033 on 3698 and misses the box. Supplying either change alone or neither misses the pair in both histories. A way to make the late change with pads remains open. These are finite checks outside Rocq.

With the [calculator](../../docs/wall-orders.md) built and the side tables generated, use the [guide](../../docs/guide.md) variables from the workspace.

```powershell
node "$pss/instrumentation/fast-reset/walk770.cjs"
& $python -B "$pss/instrumentation/fast-reset/walk770.py" $movie
```

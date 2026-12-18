# Getting −5720 on sample 3618 with the controller

**Two JP controller runs hold yaw −5720 on 3618, turn on 770 on 3619 and reproduce all eight wall IDs and outgoing facings through 1191.** The faster one has −357.783844 on 3618. The [prepared pickup](link1198.md) has −371.393738, with a different position. The controller still has to supply the missing speed and turn on the return. Neither controller run reaches nim’s T11.

The [JP replay](heading3618.py) uses the normal PSS window warp after a prepared castle approach, Kieran’s opening and the [floor 982 charge](../east-charge/README.md). I checked both inherited A and A up throughout. Neither input history presses A in PSS. Samples keep the [original movie alignment](../east-charge/README.md), counting completed updates. Both controller histories agree on the measured movement from the aimed walk through the follow-up.

## How to set the heading

1. **Finish charging 13 samples earlier.** Keep the original pads through 895. Use [these 2,676 raw stick pairs](charge3571.csv) on 896–3571 with the A history unchanged and no other buttons. The first change is (−126, −95). Steering east earlier on 981 and then straightening on 982 brings Mario to the edge on 913 at −51.047401. The older approach left on 916 at −42.899296. The new line makes 1,329 airborne returns to 982, down from 1,334. On 3570 Mario lands at −400.000214 and on 3571 he leaves at **−401.120728**, matching the old 3584 speed exactly. His X differs by 0.003418. The gain is in timing.
2. **Take the west walk.** Use the [side template](walk770.md) starting at 3572 with the changes below. The original side table starts at 3585. Row IDs refer to that table. The faster line reaches 735 at −384.883972 on 3593. Starting on 3594, walk around the west side. This avoids relying on a stick change while already locked in first-person deceleration.
3. **Set −5720 on the last walk.** Tap C-up on 3614 with the indicated stick. Mario clears wall 698, lands the walking step on 776 with action state zero and keeps his selected yaw. The camera request is active and the first-person input is still clear. Use (0, −120) on 3615, then center. The first-person input now keeps the heading through 3618. On 3619 Mario reflects on 770 with yaw −27048.

| Row | 3589, 3590 | 3610 through 3613 | 3614 with C-up |
| --- | --- | --- | --- |
| 4949 | (−17, −118), (−28, −117) | (−115, 19), (−44, 81), (−43, −126), (−43, −115) | (−43, −126) |
| 14966 | (−127, 84), (44, 85) | (−115, 19), (−64, −128), (−58, −126), (−65, −126) | (−53, −124) |

The [original walk tests](walk770.md) establish the same headings 13 samples later with the old charge. On the [old fast prefix](kick770.md) the first walking input comes on 3607 facing −32768. Twelve ordinary walks through 3618 can change yaw by at most 24,576. The shortest angular difference to −5720 is 27,048. The fast sidestep bypasses that walking limit by resetting facing to zero. The new approach gives Mario time to turn by starting the walk earlier.

## How close is the controller to the working state?

| Completed update or event | Prepared 48 | Controller 4949 | Controller 14966 |
| --- | ---: | ---: | ---: |
| 3618 facing | −5720 supplied | −5720 | −5720 |
| 3618 speed | −371.393738 | −357.783844 | −355.389618 |
| 3618 X | −5895.000 | −6038.420 | −6046.090 |
| 3618 Z | 2342.175 | 2850.729 | 2861.442 |
| 3618 floor | 1410 | 1585 | 1585 |
| 770, yaw −27048 | 3619 | 3619 | 3619 |
| 779, yaw −5720 | 3624 | 3625 | 3625 |
| 770, yaw −27048 | 3629 | 3631 | 3631 |
| 1130, yaw −6290 | 3634 | 3637 | 3637 |
| 1139, yaw +12904 | 3641 | 3644 | 3644 |
| 997, yaw −2512 | 3653 | 3657 | 3657 |
| 1198, yaw +16586 | 3663 | 3667 | 3667 |
| 1191, yaw −28856 | 3671 | 3675 | 3676 |
| Speed leaving 1191 | −318.393738 | −300.783844 | −297.389618 |
| Two movements later on 1508 | 3673 | 3677 | 3678 |
| X, Z on 1508 | 1848.671, −5646.735 | 1732.595, −5767.847 | 1867.805, −5653.521 |

**Where the 17.609894 speed gap comes from.** Row 4949 already trails by 13.609894 at 3618. It takes four more movements to reach 1191, losing one unit per movement. The first two delays come on the [crossings between 770 and 779](crossing770.md), then one going to 1130 and one going to 997. The first turn on 770 fixes X at −5895 but leaves Z 520.111 farther downhill. The [earlier position checks](window770.md) explain why a wide range of X positions can share one exit while Z remains important.

**What the speed cost means.** On 4949 the first 19 airborne movements cost 16.236755. The next three landing movements preserve speed. Twenty-one walks cost 23.100128, and four decelerating updates cost 4. The faster charge creates time for aiming. Its extra time after release also means extra movement losses. Moving the same inputs earlier again would not recover that speed.

## The one remaining change tested on row 14966

At 3678 the slower approach gets within **20.302 horizontal units** of the prepared 1508 point. From that actual controller position test four continuations, keeping the [same finishing inputs](walk770.md#one-remaining-intervention-on-14966) relative to the launch. Both camera bits are active. The optional `--buttons` comparison tests each route at 3618 and on 1508 with both A histories, 256 button combinations and nine sticks as in [the earlier test](link1198.md). All 18,432 one-update results match center on the measured movement and camera bits.

| Values supplied after 3678 | Outcome |
| --- | --- |
| Neither | No pair |
| Only speed −316.4140625 | No pair |
| Only yaw −7312 | No pair |
| Both | 1189 on 3679, T11 on 3683 at +311.4140625, 1033 on 3685 |

With both supplied and A inherited, the box responds on 3744, its star appears on 3753 and Mario collects that child on **3856**. With A up he lands and misses the box. The comparison changes speed magnitude by 21.024445 and yaw by 21,544 on one update. There is no input witness for that change.

## Next target

**Save speed on the west walk or find another way to start the turn earlier in the rear room.** On the measured 4949 line the fifth movements miss the two walls by 7.068 and 20.355 X units. At fixed 3618 position and yaw the ground model needs magnitude 364.616943 for two five-movement crossings, and the wall order then changes. At unchanged speed a joint change to yaw −5841 and Z 2352.674805 at 3618 saves two movements and preserves the order in the model. That still leaves a 15.610 speed gap at 1191 compared with row 48. The later turn remains a separate problem. These are local model and replay results. They establish neither a minimum for T11 nor an impossibility theorem.

## Reproduction

From the workspace using the [guide variables](../../docs/guide.md), run the JP replay and verify the calculator checkpoints. The CSV exports contain controller inputs only from 896 through each actual 1508 arrival. Button values exclude inherited A. The output includes speed, action, floor, wall and both camera bits. The supplied continuation appears only in the console comparison.

```powershell
$f = "$pss/instrumentation/fast-reset"
& $python -B "$f/heading3618.py" $movie --buttons --out build/pss-tyler/heading3618
& $python -B "$f/search-checkpoints.py" $movie
```

In the [calculator](../../docs/wall-orders.md), try **Select −5720 on 3618** and **Reach 1508 from −5720**. In the wall orders compare both controller lines with prepared row 48. The row 14966 drop example starts at the explicitly changed velocity.

# East exit and another walk after landing on 1787

**Freefall can carry Mario past the horizontal location of nim’s T11 at high speed with both camera bits clear. The finish room is too low.** A separate inherited-A jump kick and neutral landing give Mario two more turns at the corner. Neither experiment reached the T11 wall pair, opened the box or collected its star.

[Replay and search](unlocked_chain.py) in the JP Wafel environment with `unlocked_chain.py path/to/fast44.m64 --sweep`. The castle approach is prepared outside PSS. From the ordinary window warp onward only controller inputs are used. Kieran developed the reference recordings. All samples are completed updates. The two histories keep A held or up throughout PSS.

## Freefall through the east side

Use the floor 982 opening through 3584, then [fast44](../into-1044/inputs.csv) through 3609 and the first 18 [EAST sticks](../rear-walk/alternatives.py) through 3627. On 3628–3632 use **(24, −107), (14, −109), (3, −110), (−8, −110), (−29, −128)** in order. Hold **(0, 110)** from 3633 through 3673. No C-up is needed. The main line gives the same measurements with either A history.

| Sample | Action | X | Y | Z | Speed | XZ travel |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 3631 | Walking on 1787 | −5135.521 | −4587 | 4168 | −357.384 | 171.692 |
| 3632 | Freefall past 696 | −5082.694 | −4587 | 4092.748 | −356.284 | 91.943 |
| 3633 | Freefall past 756 | −4835.182 | −4587 | 3791.012 | −355.374 | 390.266 |
| 3663 | Freefall past 1366 | 660.590 | −6171 | −4878.588 | −329.789 | 331.217 |
| 3665 | Freefall | 1011.826 | −6321 | −5433.852 | −328.089 | 328.088 |
| 3673 | Freefall | 2397.753 | −6921 | −7626.686 | −321.284 | 321.284 |

All 41 updates after takeoff move Mario at least 321.283 horizontal units including wall pushes. Facing stays −5879. The request and first-person input bits remain clear. Changing only the 3633 stick to (−120, 0) or (120, 0) changes X velocity from +181.018 to +197.689 across those two cases. With B the same sticks give dives at −338.514 and −339.354. Z starts a ground pound and zeroes speed.

For each A history, one stick per predicted walking yaw in [−6656, −5150] yielded 148 tests and 142 freefalls. Seven constant air sticks each gave 994 continuations through 3667. Among completed positions with speed magnitude ≥306 and XZ travel ≥300, the closest to (919, −5600) was **175.344** on 3666. Use (−23, −124) on 3632 then (60, 110). Mario reaches (784.000, −6396, −5711.895) at −322.501. No landing occurred.

The full [static mesh](../../docs/wall_geometry.py) gives a useful height check. Excluding death floors 1652 and 1653, 374 of 465 upward floors extend east of X −5128. Their lowest vertex is at Y −3738, **849 above takeoff**. All 994 flights per history stayed east of that X and at or below Y −4587 at completed samples. The ordinary 78-unit floor buffer is far too small, even allowing the 110-unit rise of one ground pound. At 3665 on the main line Mario is already 3952 below the lowest vertex of floor 1510. This is a static triangle comparison and finite replay, with no universal claim about other actions, intermediate positions or object interactions.

## A second walking turn with inherited A

The [30 movement alternatives](controller_transitions.py) at 3631, 3632, 3633, 3634, 3640, 3652 and 3662 gave 210 schedules per history through 3673. Fourteen held-A schedules came down fast on 1787 at (−5178, −4587, 4168), with zero horizontal travel on the landing update. None of the A-up schedules landed after going airborne. The fastest held-A landing lets Mario choose another walk.

* Keep the main approach through 3630. Use (0, 127) for 3631–3634 with B on 3631 and 3633 only. The first B gives a jump kick. Use (0, 110) through 3641, landing at **−348.129** with facing −5984.
* Center the stick on 3642–3644. This preserves the full landing speed. Centering once more on 3645 stops Mario.
* At 3645, **(−58, −127)** gives walking at −347.029 and yaw −6392. Walls 696 and 732 pin Mario in place. Use **(120, 0)** on 3646 for another turn to yaw −4344 and freefall at −345.929. B with (0, 110) on 3645 instead starts another jump kick at −347.179.

Of 456 representative walking sticks on 3645, 75 gave walking with zero net travel, spanning yaw −6392 to −5730. The other 381 went directly into freefall over the death plane. The useful ingredient to try higher on the course is the three neutral landing updates followed by a precisely aimed walk. The corner itself offers no height recovery in these tests.

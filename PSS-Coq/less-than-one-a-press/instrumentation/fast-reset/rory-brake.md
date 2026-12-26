# Controller access to Rory Coughlan’s guardrail on 1541

**Floor 982 can bring Mario within 9.551 horizontal units of the pin at +296.31427.** Mario faces −4196 and travels toward positive Z in deceleration. Rory’s supplied line faces −24075 and travels toward negative Z in braking. The missing conditions are both the action and the approach direction.

This [JP replay](rory_brake.py) uses the ordinary PSS window entry after castle setup. It uses Kieran’s recorded opening and controller inputs only in PSS. Keeping A down across entry and leaving A up give the same results below. Counts are per A history. Distances here use (1479.999, −2786.165) as the rounded horizontal reference on the pin.

## A fast arrival from below

Use the [via1187 case](drop-cases.json) through sample 3605. Replace 3606 with (−34, −128), 3607 with C-up and (−34, −128), and 3608 with (120, 0) without C-up. Center the stick from 3609 onward. This moves the C-up tap one sample earlier than the original via1187 route.

| Sample | Action | Floor under query | Facing | Speed | X | Z |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 3607 | Walking | 1795 | +30720 | −371.314 | −5898.856 | 6475.000 |
| 3608 | Decelerating | 1794 | 0 | −370.314 | −5898.856 | 6104.686 |
| 3681 | Decelerating | 1584 | −4196 | +297.314 | 1504.536 | −3065.079 |
| 3682 | Decelerating | 1541 | −4196 | +296.314 | 1476.842 | −2795.179 |
| 3683 | Freefall | 1653 | −4196 | +295.314 | 1448.002 | −2727.613 |
| 3684 | Freefall | 1653 | −4196 | +293.964 | 1332.597 | −2457.249 |

At 3682 the game records six wall pushes on 1050 and none on 894. Velocity is (−116.328, +272.525) in XZ. Facing differs from Rory’s by 19,879 yaw units or 109.2°. The first-person input bit and the slide bit are set on 3682 and 3683. The first-person input clears on 3684.

The [30 movement alternatives](controller_transitions.py) at each of 3681 through 3684 give 120 trials through 3692. No change to pose, action, facing or speed appears before 3684. None enters braking, stays over 1541 after 3682, touches both walls in an update or reaches negative Z velocity at forward speed ≥200 during its tested window.

For the unmodified via1187 and via1188 cases the same 30 alternatives at the last ten pre-drop polls, the drop and the next poll give another 720 trials. The original freefalls remain unchanged up to and including their drops. Applying the alternatives within two updates on either side of each original C-up walk gives 300 trials. Of those, 179 change action, position, speed or facing by the original drop sample. Two observe floor 1541 including the 9.551-unit example. No trial in those sets enters braking. The comparisons end twelve polls after each original drop.

## Why C-up alone fails here

* The three ways to enter braking in `src/game/mario_actions_moving.c` are walking through `begin_braking_action`, turning around with neutral input and crouch sliding with first-person input (lines 501–513, 783–800, 962–972 and 1452–1481). Each tests the slide condition first. On PSS, `INPUT_ABOVE_SLIDE` is enough to select a slide even if C-up is active. Under the ordinary above-water check, [floor 1541](../../docs/wall_geometry.py) has normal Y 0.99505937, below the slide-terrain cutoff of 0.9998477 in `mario_floor_is_slippery`. That also holds for 1584 with normal Y 0.99221516.
* Once braking is active, `act_braking` at 1037 bypasses its usual slide exit during first-person input. A wall hit returned by the ground step calls `slide_bonk`. At forward speed above 16 it moves into backward knockback. At negative speed it stops. Glancing pushes or lower-body corrections can still preserve braking if the ground step does not return a hit.
* Once deceleration is active, `act_decelerating` at 1072 skips ordinary steering and action changes during first-person input. It can reflect off very slippery walls without switching to braking. This explains how Mario crosses the course at speed but misses the pin action.
* The earlier [Z and C-up technique](../../docs/steering-390.md) does provide braking above 300 in magnitude. Its speed is negative. A series of ordinary braking wall hits cannot turn that into the observed positive-speed arrival.

For an approach from flatter road 1230/1231, the [mesh](../../docs/wall_geometry.py) gives X from 1456 to 2275 and Z ≥−965. With Rory’s fixed facing, the ratio of horizontal speed magnitudes is about 218.964 / 198.878 = 1.101. An uncorrected straight path to the pin would therefore need roughly 2005 units of X travel for at least 1821 of Z. Only about 795 units of X are available from the right edge. That estimate concerns the straight path only. It leaves other headings, wall corrections, air transitions and other entries open.

Run `rory_brake.py path/to/fast44.m64` under the workspace Wafel Python interpreter. Add `--quick` for the close route and its 120 alternatives per history. No global reachability claim follows from these tests.

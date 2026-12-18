# Steering on floor 1410 near the 3629 turn

**Mario can steer once within 0.014 units of the desired position.** He arrives 16 updates later, 22.639 speed short and facing −4471. A separate approach gets within three yaw units of +1130 but starts 326 units too far west. Both transitions spend the available speed on one grounded slide update. The [5057 pickup](reset-bypass.md) still uses two supplied headings.

The [JP replay](regain3629.py) uses the ordinary PSS warp from the prepared castle approach, Kieran's opening and the floor 982 charge. nim identified T11. Every in-level change here is a controller input. The comparison point after 3629 is X −5895, Z −1575.138916, forward speed −361.780701 and yaw zero. The prepared trajectory changes yaw to +1130 **before** the next movement. The table gives actual controller arrivals **before** pressing B and the resulting facing **after** that next movement.

| Approach | Sample | X, Z | Speed | Facing | Observed yaw after B | Largest speed magnitude after one more centered update |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| West walk | 3645 | −5895, −1575.125122 | −339.141632 | −4471 | −4983 to −3981 | 97.244766 |
| East walk, shallow | 3653 | −5945.425, −1454.310 | −326.561523 | +102 | −410 to +614 | 97.079582 |
| East walk, steeper | 3653 | −6221.163, −1524.433 | −328.653931 | +621 | +109 to +1133 | 96.762810 |

The west route uses fast44 through 3622, walks with (−71, −84), (−63, −90), (−54, −96), (−45, −104), presses Z + C-up with (−29, −62) on 3627 and centers through 3645. X and Y match the reference exactly. Z differs by 0.0137939453125. Centering again keeps braking at yaw −4471. B with (−120, 0) gives −4966 at speed −333.646. B with (120, 0) gives −4034 at −327.636.

The two east routes share the [east turn](slide-corner.md) through 3632, then use different final walks before Z + C-up on 3636. On the steeper route B with (120, 0) gives **+1133 at −320.033**. The next centered update gives +1146 at −96.763. The shallow route can reverse the sign of X velocity. B with (−120, 0) gives +13.033 X velocity while (120, 0) gives −18.888.

## Why the turn lasts one update

In `src/game/mario_actions_moving.c`, `act_braking` tests B outside its first-person condition. It requests moving punch. On this slope `act_move_punching` checks sliding before the held-A jump kick. In `update_sliding_angle` the game copies the fast XZ velocity for this movement and limits the stored slide vector to 100. The JP replays stayed grounded in butt slide. Both first-person flags remained active through the turn and cleared on the following centered update, after the speed loss.

The test covers 1,025 raw sticks per approach with B, the grid −128 through +120 in steps of eight on each axis plus (127, 12). The script checks both A histories from entry. All 6,150 branches matched between histories in paired comparisons. No sampled B update produced +1129 or +1130. The ranges above are extrema of the sample, with gaps. These results leave other approaches and other actions open. The useful target would be a turn that retains speed into a **second** movement, or a trajectory that already has the necessary heading when it enters this stretch.

Running the same script with `--full` also checks every raw stick pair with B at the steeper east arrival with inherited A. Among all 65,536, the only facings at or above +1100 are +1106, +1116, +1126 and +1133. The two desired values are absent. A close facing on the slide would still need a way to preserve speed.

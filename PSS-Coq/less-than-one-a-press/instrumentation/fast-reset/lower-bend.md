# Can we enter the 1155 and 1195 hold?

**Mario reaches floor 1466 with more than enough speed, but travels across the corner in deceleration.** The [calculator’s hold](../../docs/brake-holds.md) requires braking into the corner. Neither of these controller approaches gave that combination.

## Return from 982

Follow the JP `approach-1191` inputs through sample 3625. At 3626 press C-up with (−53, −112), then resume the original pads. Kieran’s opening and the floor 982 charge run from the standard window warp. The castle setup precedes the claim. Nothing is supplied in PSS.

| Sample | Floor | Forward speed | Facing | X | Z |
| --- | --- | ---: | ---: | ---: | ---: |
| 3673 | 1461 | −313.837 | −7374 | −2122.028 | −3993.443 |
| 3674 | 1466 | −312.837 | −7374 | −1881.153 | −4131.703 |
| 3675 | 1458 | −311.837 | −7374 | −1683.443 | −4363.048 |

At 3674 Mario is 43.013 units horizontally from the supplied starting point. With negative speed, his facing corresponds to travel yaw +25394, about 80° off the modeled −25552. The log shows five pushes from 1157, then 1155 and 1195. The last two probes occur at different heights, −3069.346 and −3046.708. They cannot be one double push. Both first-person flags remain active here.

Each of the 30 standard input alternatives was tried for four updates starting separately on 3669 through 3675. All 210 trials preserved the recorded action and motion. Adding Z alongside C-up back on 3626 instead gives braking at −353.237 on 3627. Wall 770 stops Mario on 3632. These checks agree with A held, released on 3626, or up throughout.

The wider inherited-A survey varied the 3626 stick over X −76 through −40 and Y −128 through −61 with C-up. It used a stride of four on each axis for C-up with Z, C-up with B and no buttons. In 3,026 branches, 190 grounded observations on 3650–3690 came within 200 horizontal units and 120 vertical units of the target. All were decelerating. Of these, 108 were on 1466, 68 on 1467, and 42 logged both walls. None showed connected pushes from the two walls. Counts include duplicate states. A branch stops on a missing or death floor.

## Braking from the upper arch walk

Change the last walking stick on 513 or 514, then hold centered C-up. Of 183 sampled walks ending at yaw −25856 through −25169, 146 entered braking. All 146 lost support on 536 or 537. Fifteen encountered 1692 first. The other 37 started a butt slide. These are repeated stick samples across four headings on 513 and eleven on 514. Counts agreed with inherited A, release at C-up and A up throughout.

This leaves a late transition into braking and a different direction open. A useful approach would need to change the action before the corner while surviving the preceding walls. The tests do not exclude the hold globally or demonstrate a pickup.

Run [lower_bend.py](lower_bend.py) with the workspace JP Wafel Python, `-B`, `build/pss-tyler/into1044/fast44.m64` and `--broad`. Omit the last option to skip the 3,026-branch survey.

# Can a jump kick or a late brake move the first fast slide off the chute?

**The jump kick reached a grounded butt slide at −359.374. Mario was still on the road when the stored slide speed fell to 100.** None of these JP trials entered airborne butt slide on that fast update or either of the next two. None retained a forward speed magnitude of 306 on the next update. This leaves a gap to nim’s T11 even-yaw finish. The 306 screen is a search target, not a proven minimum.

## The two polls that matter

Use [row 8963](turn-drop1191.py) through sample 3626. The table shows signed forward speed with A held from before the PSS window warp. Leave all other buttons up except where shown.

| Sample | Stick | Extra buttons | Action | Floor | Speed | Facing |
| --- | --- | --- | --- | ---: | ---: | ---: |
| 3626 | As recorded | As recorded | Walk | 1790 | −362.773 | −5969 |
| 3627 | (0, 120) | B and C-up | Jump kick | 1783 below | −361.875 | −5969 |
| 3628 | (0, 120) | | Jump kick | 778 below | −361.025 | −5969 |
| 3629 | (0, 120) | | Freefall land | 782 | −360.175 | −5969 |
| 3630 | (0, −120) | | Butt slide | 1659 | −359.374 | −5986 |
| 3631 | (−120, 0) | | Butt slide | 1658 | −97.163 | −5521 |
| 3632 | (−120, 0) | | Butt slide | 1658 | −94.474 | −5062 |

On 3630 Mario has 359.374 horizontal velocity at (−6238.524, −4507.510, 3235.006), but the magnitude of the stored slide vector is already 100.000. In `mario_actions_moving.c`, `update_sliding_angle` copies the velocity before capping that vector. The next grounded slide uses the capped vector. To switch to airborne steering, `common_slide_action` needs the ground step to report that Mario left the ground.

Giving Mario 128 stick directions at radius 120 plus center on 3630 still kept him on 782 or 1659. All 129 reached 1658 on the next poll with at most 97.2575 speed magnitude when steering left. Centering on 3628–29 instead and steering right after 3630 gave −356.374 on 1659 and at most 97.4001 magnitude on 3631. With A up the first line gave moving punch on 3627, grounded slide at −339.904 on 3628 and −99.201 on 3629.

## How far up can braking take the first slide?

For both A histories use row 1456 through 3633, Z and C-up at (−85, −85) on 3634, (0, −120) on 3635, then center through 3657. Braking reached floor 1406 at −323.938. B at (−85, −85) on 3658 started a slide on 1416 at Y −3858.753. The signed display read −316.773 but wall 1128 had already reduced horizontal velocity to 90. Steering left gave −86.153 then −82.533. The best next speed magnitude in the late brake menu was 98.2813 rounded upward, on 1417.

## Scope and replay

Use the JP Wafel Python runtime from the workspace root with [chuteLip.py](chuteLip.py), followed by `build/pss-tyler/into1044/fast44.m64` and the flags below. Kieran provided the opening. The driver replays from the normal PSS warp after the castle setup and checks that A stays held or stays up without a new press. Only full controller checkpoints are restored.

| Flags | Fast slide trials with A held | Fast slide trials with A up |
| --- | ---: | ---: |
| `--width 8` | 5,586 | 0 |
| `--direct --width 8` | 3,147 | 756 |
| `--late --width 16` | 1,145 | 1,145 |

Each count is a trial with a recorded butt-slide speed magnitude of at least 306. Menus may repeat states. The separate `--witness` mode checks the two 8963 releases above.

The seven prefixes branch in the last eight samples through the original C-up input. The first two menus use eight directions and the recorded stick, with B and C-up or Z and C-up followed by a braking B option. Each gives 2,388 starting branches per A history. The first menu centers in air for up to 24 updates, skips duplicate rounded launch keys, then tries up to three neutral waits and eight release directions, with no buttons, C-up or Z and C-up. The 1,082 retained fast landings with A held were on 1790 (659), 1787 (225), 782 (142) and 778 (56). With A up none met the landing filter.

The direct menu also checks the initial slide and tries four cardinal air sticks for up to 15 updates before releasing along the same direction, opposite or (0, −120). The late menu extends the brake past the first eight B timings, testing nine B sticks on 131 fast braking updates per A history. Each menu uses a fixed sideways stick for two follow-up updates. These are finite controller tests. They cannot exclude different timing, stick sequences, contact positions or other parts of PSS.

# Can Mario land on Rory's corner from above?

Yes, at ordinary speed. In JP Wafel the route below reaches floor 1541
in freefall and lands 8.960 horizontal units from the prepared freefall
example in [the guardrail notes](../../docs/rory-pin.md). What happens next
depends on the stick. Neither branch gives Rory Coughlan's launch.

Use [Kieran's opening](../east-charge/verify.py) from `fast44.m64` through sample 476, using the
project's aligned sample numbers. Run once with inherited A and once with
A up throughout. The castle approach is prepared outside PSS. From the
normal window warp onward only controller inputs are used.

| Samples | Raw stick | Extra buttons | What to watch |
|---|---|---|---|
| 477–490 | (40, 65) | None | Approach the upper rail |
| 491–507 | (−127, 60) | None | Turn across the road |
| 508–518 | (127, 10) | B on 508 only | Roll out and reach floor 1698 at +74.717 |
| 519 | (−10, −70) | Z | Start freefall at +74.317 |
| 520–535 | (58, 15) | None | Drop toward the corner |
| 536 | (57, 0) | None | Floor 1541 under Mario, vertical speed −68 |
| 537 | (−127, 0) | None | Land at (1471.079224, −1942.605347, −2786.997314) |

The landing has yaw −28708 and speed +52.532711. Matching the prepared
example exactly would require 4340 more yaw units and 254.648167 more
speed. These differences describe one example, not a minimum.

| Stick on 538 | Speed | Wall pushes | Action | Next update with centered stick |
|---|---|---|---|---|
| (0, 0) | +53.225010 | 894 → 1050 | Grounded butt slide | Slides onto floor 1584 |
| (−127, −30) | +53.037514 | 894 → 894 | Airborne butt slide | Backward air knockback |

I tried every raw stick pair on 538 with no additional buttons. Each A
history gave exactly the same split. The 42,578 inputs with 894 → 1050
and 11,047 inputs with four 1050 pushes stayed grounded. The 11,911
airborne inputs got two 894 pushes. No stick alone combines the airborne
slide and a 1050 push from this exact landing.

After specifically choosing (−127, −30) on 538, all 65,536 raw stick pairs on 539
gave backward air knockback, separately with A held and released and no
additional buttons. The prepared example gets 894 → 1050 → 894 → 894
and an airborne butt slide on the same update. The next search should
change the velocity before landing.

The existing upper charges give speed in the wrong direction. The east
and west departures start freefall at −200.853333 and −200.340363, but
their X velocities are only −1.854937 and −0.013179. For each side and
each A history, 30 movement sequences and 65 stick inputs checked for four
updates produced no adjacent 894 → 1050 pushes within an update.
That leaves earlier changes to either approach open.

Run the project Wafel Python from the workspace root with
`instrumentation/fast-reset/rory_upper.py` under the PSS project and
arguments `build/pss-tyler/into1044/fast44.m64 --upper build/pss-tyler/upper --sweep`.
Omit `--sweep` for the quick controller replay and movement comparisons.

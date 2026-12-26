# A controller charge at the upper arch

**The left post of the arch holds Mario on floor 1220 for 1,568 consecutive updates.** I got +272.800262 in braking and a +273.629425 airborne butt slide out of it. This is a playable second use of the kind of corner Rory Coughlan demonstrated 1,142 units farther down the slide. The arch and Rory’s 894 → 1050 corner are separate. The arch launch alone does not collect the box star.

## How to play it

Start at the usual PSS window warp after castle setup. The [JP replay](rory_arch.py) uses Kieran’s fast44 opening through poll 461. Choose inherited A or leave A up and keep that choice throughout. Both give the following observations. Numbers are raw stick coordinates. A dash means no other button.

| Polls | Button | Stick |
| --- | --- | --- |
| 462–479 | – | (27, 127) |
| 480 | B | (0, 127) |
| 481–501 | – | (0, 127) |
| 502–504 | – | (−10, 119), (−8, 98), (−8, 124) |
| 505–509 | – | (−7, 8) |
| 510–514 | – | (−127, 104), (−123, 105), (−127, 115), (−100, 97), (−117, 123) |
| 515–2102 | C-up | (0, 0) |
| 2103 | B | (0, 120) |

The earlier dive slide and rollout put Mario near the **right** edge of 1230 at (2212.189, −444.603) in XZ. Walk nearly straight for eight updates. Use the last five to turn left, finishing just before the ground steepens. Poll 514 ends at (2167.893, −963.720), facing −24568 at +36. The facing lies in the sine-table bin for −24576. The west and downhill components have exactly the same magnitude.

C-up starts braking while the floor is still flat enough. The steeper descent builds speed. By 534, Mario is at (1466.079, −1665.534) at +74.919. The next update gets the first two pairs of contacts. The face across the post (1687 or 1688) pushes him toward positive Z. Its side (1689) pushes him east. The game tests both faces at the same proposed position in a wall query.

| Polls | Pairs on each update | Number of updates |
| --- | ---: | ---: |
| 535–1021 | 2 | 487 |
| 1022–2102 | 4 | 1,081 |

The two triangles on the front of the post can trade places within one update. Both work. The replay checks every update for the action, facing, paired contacts, increasing speed, position on the road and the absence of a new A press. On 2102 Mario is at (1480, −1828.662476, −1644).

## The release matters

| Poll 2103 | Result | Speed | Next poll with stick centered |
| --- | --- | ---: | --- |
| Keep C-up | Freefall, facing −24568 | +272.926453 | Freefall at +271.576447 |
| B, centered | Butt slide on 1220 | +268.156799 | Butt slide at +98.692139 |
| B, (0, 120) | Airborne butt slide, facing −24602 | +273.629425 | Airborne butt slide at +272.279419 |
| B, (−117, −49) | Airborne butt slide, facing −24108 | +264.451233 | Airborne butt slide at +263.101227 |

The (0, 120) branch ends at (1429.005, −1828.662, −1694.741), already west of the left road edge. It sees 1688, 1689, 1690 and 1699. It has a new steering opportunity in the air. It cannot simply keep braking to +300 here.

At each of 2099–2103 the replay tries 65 B releases and the 30 standard movement alternatives. The last poll admits 23 airborne releases of 65. The other four each admit 22. After five polls the 30 alternatives starting on 2103 give 17 freefalls, five dives, five airborne butt slides and three grounded butt slides per A history. These are finite tests.

## Two flights from the arch

**At 2090, Mario can fly to the finish room.** Follow the input list above only through 2089. Press B with (67, 100) on 2090 to launch at +271.127411. In [the flight replay](rory_arch_flight.py), aim 9216 yaw units relative to facing for eight inputs, then 14336 through update 40. Aim 16384 until the yaw turns positive, then along Mario’s facing through update 69. The script recalculates raw sticks for camera motion and replays the identical stick sequence with A up.

| Poll | A held from entry | A up throughout |
| --- | --- | --- |
| 2130 | Rebound on 1585 at +234.206528, yaw −5642 | Same |
| 2131 | Vertical speed +33.5 | Vertical speed +9.375 |
| Highest clearance after the rebound | 449.839355 | 183.845215 |
| Return to ground | 2159, floor 1785 at +220.565536 | 2149, floor 1585 at +219.056412 |

That difference comes after both versions get a rebound at +37.5. The A-held flight lands in the room at (−6631.365, −4587, 4792.488). Mario never gets the more than 500 units of clearance needed to re-enter freefall in time for a ground pound. With centered inputs after 2159 he hits wall 1637 four updates later.

**At 2100, Mario can get height at the expense of direction.** Use B with (0, 120), then aim 13312 relative to facing through air update 27 and 16384 thereafter. On 2127 Mario rebounds on the raised platform 1394 at +248.535156. He enters freefall over 982 at +243.121307 on 2131. The gap with A held is 947.741 but the facing is −9822. He crosses westward along Z −1828 on the wrong side of walls 764, 765 and 766.

For each flight and each A history the replay also checks the 30 movement alternatives at six points around the bounce and transition, following each for eight updates. No box, star spawn or pickup in those windows. Use `--csv` with an output file to record the exact controls and frame states from B onward.

From the workspace run the JP Wafel Python with `-B`, [rory_arch.py](rory_arch.py) and `build/pss-tyler/into1044/fast44.m64`. The prepared castle approach is outside the in-level claim. No PSS state or heading is supplied.

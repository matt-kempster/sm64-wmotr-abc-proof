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

**[Letting go of A after the rebound](rory1394.md)** puts him low enough to fit under the roof. A dive on 2134 gets through at +37.398. Launching on 2068 and bouncing on 1395 instead gets through at +219.522 in freefall and hits wall 772 one update later.

For each flight and each A history the replay also checks the 30 movement alternatives at six points around the bounce and transition, following each for eight updates. No box, star spawn or pickup in those windows. Use `--csv` with an output file to record the exact controls and frame states from B onward.

## Could better stick choices save the 1585 bounce?

**Under the ordinary flight assumptions, the gap stays below 499.760.** The cutoff is strict. The airborne butt slide only changes into freefall after the timer passes 30 and the measured gap exceeds 500. An extra 50 units of height on the 2090 replay would still leave Mario short.

### Every raw stick at three release times

The [release check](rory_arch_sticks.py) restores one controller checkpoint at a time and tries B alone with every signed-byte X and Y pair. Counts are **per A history**. Both histories agree on the counts and extrema. This covers those three checkpoints and the named button combination.

| B poll | Airborne slide | Grounded slide | Fastest airborne |
| --- | ---: | ---: | ---: |
| 2090 | 33,970 | 31,566 | +271.988617 |
| 2100 | 37,922 | 27,614 | +273.250854 |
| 2103 | 38,759 | 26,777 | +273.629425 |

Every airborne result had zero vertical speed, Y at or below −1828.662, and yaw between −25080 and −24069. The table comes from JP Wafel. There is no claim that these were all possible departures from the arch.

### What the proof covers

[RorySteering](../../proofs/RorySteering.v) checks both generated direction tables and the positive high-speed calculation. Each ordinary airborne update spends a common stick input on acceleration and yaw. In particular, new speed + absolute yaw change divided by 256 is at most old speed + 1.16. Turning 512 units therefore costs at least 0.84 speed. We also use a separate gain cap of 0.16. The two bounds together are stronger than treating steering and speed as independent.

[RoryFlight](../../proofs/RoryFlight.v) allows a fresh stick every update. Start with forward speed at most +274, yaw at least 24000 units away from positive Z, initial Y at most −1820, zero vertical speed and the ordinary fall. The speed model uses the binary32 speed calculation for inputs between +36 and +512, normalized magnitude in [0, 1] and up to 1.01 yaw units of error including integer conversion. It uses the same yaw and speed on either side of a first rebound on 1410, 1417 or 1585. The game can aim at any nonvoid upward static face afterward.

* Through 44 incoming updates, the cost of the turn limits speed at the bounce. A faster arrival still faces farther away from the box. The proof counts lost forward distance for the first ten steering updates after the rebound. By then, even if we stop charging for the facing error, Mario cannot get a gap above 500.
* From 45 incoming updates onward the bounce itself is too low. The hypothesis allows a landing 80 units above the height at the start of the landing update, with ordinary gravity and the −75 terminal fall. The lowest upward static floor above the death plane is at Y −4587.
* After the rebound, allow the full +37.5 rise with gravity four through 29 updates, and a vertical change at most −100 thereafter. Allow one extra net unit of Z beyond the total of the velocity projections and two units of extra clearance beyond the unrounded planes and rise. The proof uses the 1,126 static mesh triangles for each version. These are motion and surface hypotheses. It does not prove every game execution follows the model.

The [numeric replay check](rory_arch_model.py) compares each full airborne update of the 2090 route against the speed expression and yaw tolerance. It checks the start and queried floor projections, Z travel and gap from the bounce through the last full airborne update. The largest positive excess in Z was under 0.00053 and the largest excess in clearance was under 0.062, across both A histories. The check uses the actual raw controls recorded on the A-held branch for both.

The 1394 platform, higher rails, a push beyond those allowances, a different action and a different kind of finish are still outside this result. Rory’s own 894/1050 launch also lies outside the +274 speed range.

### Reproduce

From the workspace run the JP Wafel Python with `-B`, [rory_arch.py](rory_arch.py) and `build/pss-tyler/into1044/fast44.m64`. The prepared castle approach is outside the in-level claim. No PSS state or heading is supplied. Run [rory_arch_sticks.py](rory_arch_sticks.py) and [rory_arch_flight.py](rory_arch_flight.py) with the same opening. For [rory_arch_model.py](rory_arch_model.py) give the opening followed by `build/pss-tyler/corner-study/surfaces`. The proof command inside PSS is `bash pipeline/discipline-check.sh --full-build`.

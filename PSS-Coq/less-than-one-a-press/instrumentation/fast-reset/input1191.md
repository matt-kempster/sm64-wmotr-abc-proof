# How late can we turn on the +19402 drop?

**A two-unit stick change on 3626 sends Mario back west through 1184.** The catch is timing. When he reaches floor 1509 he is still on the ground at −271.171. A larger stick change skips 1184 and brings him back at +295.171. Neither line produces the westward freefall we want.

These are [JP controller replays](input1191.py) using Kieran’s opening. The existing castle approach is prepared. From the ordinary PSS window warp onward only inputs change. We ran A held from before entry and A up throughout separately. No new A press. The crossings below match on both. None of the five example replays reached nim’s T11 pair, opened the box or collected the star through 3720.

## One input makes a difference

Take the [slower 1201 bypass](launch1184.md), row 103553, through 3625. Press C-up on 3626 at the stick below, then (0, −120) on 3627, then center. All five start the last walk at −361.171. West means negative X velocity, which can occur with either sign of forward speed.

| Stick | Walking yaw | What changes | Signed speed and yaw there |
| --- | ---: | --- | --- |
| (−72, −125) | −7866 | Original drop on 3699, still going **east** | +288.171, +19402 |
| (−70, −125) | −7733 | West after 1191 on 3705, west on 1509 on 3716 | −282.171, +26785 then −271.171, +23343 |
| (−71, −127) | −7725 | West on 1509 through 1184 one update earlier, on 3715 | −272.171, +23351 |
| (−65, −128) | −7281 | Wall 1191 on 3693, only −25.239 X velocity | +294.171, −885 |
| (−42, −128) | −5575 | Turn on 1190 on 3690, west on 1509 on 3692 | +297.171, −6647 then +295.171, −6647 |

The two-unit change takes 1200 → 1026 → 1184 → 1035 → 1192 → 1038 → 1191 → 1037 → 1189. The faster line through 1190 gets to X 1403.340, Z −5583.619 with X velocity −175.833. Wall 1042 sends Mario back east on 3693. By the next turn on 1189 on 3696 he has +291.171 facing −10089. A return to the right floor alone buys no control over the next turn.

For each A history, testing all 65,536 raw stick pairs on 3626 gave 447 walking results and one wall stop, grouping by action, yaw, speed and XYZ position. We followed the first stick in ascending X then Y order in each group through sample 3720 or until speed magnitude fell below 250. Of 448 representatives, 42 reached floor 1509 heading west, three of those after a sign flip on 1184. Thirteen had wall 1191 and westward velocity. Only the original stick gave air at X > 0 and Z < −5000 above the cutoff. That rectangle is a search filter. The grouping leaves unobserved game state open, so the continuation results apply only to the representatives.

## The techniques do change yaw

On each of the [seven +19402 lines](after-drop1191.py), we kept the original last walking stick and varied all 256 combinations of B, Z, L, R and the four C buttons on that single update. We used (0, −120) next, then six centered polls. Each line gave five distinct eight-update action and motion histories per A history. The 32 combinations with C-up and neither B nor Z were the only ones still above 350 speed magnitude by the eighth poll. All others ended below 100 by then.

On row 103553, these additional timing and stick comparisons explain why a real steering input can still lose the route.

| Input change | Result |
| --- | --- |
| Move C-up earlier to 3625 | Mario faces −32768 on 3626 and stops on 3632. |
| C-up with (7, 0) then repeat independently with (8, 0) | The first stops against the wall. The second walks at −361.171, yaw −4096, then faces −32768. |
| Delay C-up until 3627 and steer on 3628 at (±120, 0) | Extra walk at −360.071 and yaw −5818. Left and right slide at −352.919 and −351.242 with yaws −6330 and −5329. Both fall below 98 magnitude on 3629. |
| Z + C-up on 3626, center, then B with (±120, 0) | Braking changes to a slide on 3628 at −345.903 or −343.700, yaws −6746 and −5753. Both fall below 98 magnitude on 3629. |
| B + C-up on 3626 | With A held, the kick keeps −6144 facing and lands at −349.936 on 3629. The automatic slide is down to −97.246 by 3631. With A up, Mario punches and reaches −97.227 by 3629. |

## What if we wait until deceleration?

The last walk is 3626 except on row 155, where it is 3627. C-up sets the camera request on that walk. The first-person input is active one poll later. Both bits stay on through the start of freefall 73 polls after the walk. That includes the approach to wall 1015 at +19536, the turn to +8448, and the turn on 1201 to +19402.

* For each of the seven lines, at each of those 73 polls we tried the [30 movement alternatives](controller_transitions.py). Each test compares only the 2–4 input sequence, truncated at the drop. Across both A histories that makes 30,660 tests.
* We also held 12 button choices crossed with seven sticks for all 73 polls, another 1,176 tests. All of these changed the neutral-input bit at least once. In 98 the camera yaw changed too.

No tested sequence in that interval changed the request, first-person input, action, Mario’s yaw, speed, velocity, position, floor, wall or ordered pushes during its comparison window. The steering we did find happens earlier and changes which walls Mario reaches. Other histories remain open.

## Another line lets us brake much later

Use [row 1456](turn-drop1191.py), which normally falls at +292.084 facing +18918. Keep its stick (8, −67) and add Z to C-up on 3634. Mario brakes down wall 779, crosses floor 1417 at −330.755 on 3653 and reaches wall 1130 at −326.431 on 3657. He faces +5117 throughout. Wall 1128 stops him on 3658.

Start the 30 movement alternatives on every poll from 3636 through 3658. Center after each sequence for seven observed updates total. On **211 of 690** trials per A history Mario changed yaw above 300 speed magnitude within the first six updates. In every such case magnitude dropped to 300 or less on the very next update. There was no air above 300 in any of the seven-update comparisons. The extra braking time extends the opportunity to steer, but none of these turns kept the speed.

## Reproduce

From the workspace root in PowerShell, use the JP Wafel build and local opening movie. The five checkpoint replays and stick sweep work without the archived input tables. The final two commands use the seven [drop schedules](after-drop1191.py) and their controller banks.

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$probe = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/input1191.py'
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $py -B $probe $movie --picks
& $py -B $probe $movie --sticks
& $py -B $probe $movie --brake
& $py -B $probe $movie --buttons
& $py -B $probe $movie
```

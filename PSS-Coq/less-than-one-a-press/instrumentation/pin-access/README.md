# A faster braking hit at Rory Coughlan’s pin

**Mario now hits both walls in braking at +118.177994. He still leaves on the next update.** This beats the [earlier +71.400 downhill braking hit](../fast-reset/rory-downhill.md). The separate [faster airborne bypass](../fast-reset/carry544.md) gets around the corner. Here we deliberately try to catch it.

## Controller route

Use Kieran’s fast44 opening through sample 461 from the normal PSS window warp after castle setup. Keep A held across the warp and throughout the route, or keep it up throughout. Both work in the JP replay. All remaining inputs are below. Sample numbers count completed polls.

| Poll | Stick | Extra button | What to look for |
| --- | --- | --- | --- |
| 462–470 | (−24, 127) | None | Aim the dive slide |
| 471–479 | (−8, 127) | None | Make a small correction |
| 480–501 | (0, 127) | B on 480 only | Roll out and land at +104.525 on 1231 |
| 502 | (0, −120) | None | Turn around at +104.125, preserving yaw −32269 |
| 503 | Center | C-up | Interrupt the turn with braking at +103.725 |
| 504–523 | Center | None | End at X 1479.888672, Y −1942.605347, Z −2786.142822 on 1541 |
| 524 | Center | None | Five pushes from 1050, then floor 1584 at +118.304184 |

On 523 wall 894 pushes Z from −2829.310 to −2786. Wall 1050 then pushes X from 1455.031 to 1479.889. Mario is pointing almost straight down the road. He barely moves back toward 894 before passing it.

## Could a different input keep him there?

The [JP sweep](entry.py) varied two dive sticks, the B poll and the rollout stick across 35,937 inherited-A schedules. Of the 7,537 in braking at +80 or faster on the C-up poll, six reached the consecutive 894 then 1050 pushes in braking on 1541 in the tested window. All six were on 523. None repeated on 524. The same six schedules reproduced on the A-up control. The grid stops at most 57 polls after B, screening the first passage through the corner.

* On each of the six hits we tried the [30 movement alternatives](../fast-reset/controller_transitions.py) at each poll from 519 through 524, observing 12 updates per branch. Of 1,080 branches per A history, 135 produced airborne butt slide. None had the push pair on two updates.
* From the fastest approach with inherited A, press B on 523. Across all 65,536 sticks there were 37,621 grounded and 27,915 airborne butt slides. The fastest launch was +119.157967 at (−18, 126). All 27,915 airborne starts went into backward air knockback on the next **centered** poll.
* Delay B to 524 after hitting the pin. All 65,536 sticks produced grounded butt slide. None repeated the pair.

## Would one free turn be enough?

[The local calculator test](orientation.py) grants a new fixed direction for braking after 523. This is a deliberately generous diagnostic. The controller runs above never make that turn. We used one representative yaw per sine-table bin and the [two-probe corner model](../../docs/brake_hold.py), limited to 128 units per axis around the corner and supports 1220 and 1541.

For the fastest line, 208 of 4,096 representatives complete the next local update with another pair. The nearest is −26208, **6,061 yaw units** from the actual facing. Out of 24,576 tests over all six starts, just three pass +136, all in the −24544 bin. The best gets to +272.019257. Even granting another free direction at each of the three terminal positions, **zero of the 12,288** next movements finish inside this model. At each position 1,294 directions reach floor 1584, 1,299 lose local floor support and 1,503 leave the search square.

This rules out these particular local continuations in the calculator. It leaves earlier changes of direction, different entry speeds and other contacts open. The [prepared pickup](../../docs/rory-pin.md) needs the demonstrated +316.242798 pre-B state to reproduce its +305.221619 flight. No controller run here reached that state or picked up the star. The useful next test would be to find a higher-speed entry already moving diagonally toward both walls, before relying on the pin for a charge.

## Replay

Use the [local JP interpreter and project variables](../../docs/guide.md) at the workspace root. The first command verifies the six controller runs, both A histories and transition menu. The next two reproduce the inherited-A searches. The final command uses ordinary Python with the generated geometry already in the project.

~~~powershell
$dir = "$pss/instrumentation/pin-access"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B "$dir/entry.py" $movie menu
& $python -B "$dir/entry.py" $movie grid
& $python -B "$dir/entry.py" $movie B
python -B "$dir/orientation.py"
~~~

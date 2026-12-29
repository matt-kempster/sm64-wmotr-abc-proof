# A late controller turn above Rory’s road

The [follow-up comparison](../../docs/pin-late.md) improves the exact-heading landing to +30.747 and separately matches the 1220 pickup coordinates at +54.160.

**The exact facing works from the upper arch, at low speed.** The fast
floor 982 returns still travel the wrong way. These are separate replays
with inherited A, from the usual JP PSS window entry and Kieran’s opening.
No pose, speed or action was supplied inside the stage.

## The arch turn

Change the rollout to land on the east side. Go neutral once, walk east
for five polls and center the stick for eleven. Then walk west and downhill
for six polls and hold Z for three. The crouch slide takes the new facing
into freefall. Re-aiming the stick at −2560 relative to facing on each air
update keeps the landing on 1541.

| Sample | Action and floor | Speed | Facing | X, Y, Z |
| --- | --- | ---: | ---: | --- |
| 517 | Freefall land stop on 1698 | +78.541 | −31261 | 2163.251, −1370, −1672.457 |
| 518 | Neutral on 1698 | 0 | −31261 | 2163.251, −1370, −1672.457 |
| 540 | Walking on 1697 | +6.228 | −24368 | 2164.021, −1370, −1708.436 |
| 543 | Freefall above 1541 | +6.228 | −24368 | 2151.672, −1370, −1720.303 |
| 560 | Freefall land on 1541 | +25.010 | −24368 | 1994.395, −1857.996, −1938.107 |

Both horizontal velocity components are negative at takeoff and landing.
This matches one requested facing. The stop costs all the incoming speed.
It does not connect to the fast prepared flight or demonstrate a pickup.

## Why the fast returns differ

Eleven floor 982 returns include the archived fast drops, the earlier walk
via 1188, both 890 lines and the downhill alternatives. Start two polls
before the last speed sign change and vary inputs around the fall.

* 3,150 trials use the 30 movement alternatives, with each start through
  the first poll after the drop. Examples include B with C-up, delayed
  C-up, braking, camera changes, crouch redirects and rollout timing.
* 5,632 hold every subset of B, Z, L, R and four C buttons through takeoff
  at stick (−128, −8), starting either two polls before the sign change or
  one poll before takeoff.
* 8,448 re-aim the stick every poll in 32 relative directions, crossing
  six button choices with four timings around takeoff.

None of the 17,230 schedules changed motion or action before or on the
drop. Both the first-person input and request remained set through that
point. On the next poll the first-person input was off in every case,
with 15,547 freefalls, 880 dives and 803 ground pounds. Starting there,
no test turned both velocity components negative, changed facing or
reached 1541 or 1220 while still in the observation window. We stop at
the first sample below Y −2024 or speed magnitude 200, or 20 polls after
the drop, whichever comes first.

For two of the fastest westward drops we also tried every signed byte
pair for the stick on the very next poll, once with inherited A alone and
once adding B. Each row covers 65,536 stick pairs. Distance is horizontal
to the prepared landing at X 1462.250122, Z −2784.938477.

| Poll | Extra button | Facing for every stick | Least Z velocity | Least increase in distance |
| --- | --- | ---: | ---: | ---: |
| 3687, fastDrop-4196 | none | −4196 | +274.544 | +300.522 |
| 3687, fastDrop-4196 | B | −4196 | +38.744 | +44.424 |
| 3693, 890 | none | +24790 | +206.418 | +232.217 |
| 3693, 890 | B | +24790 | +195.602 | +219.350 |

The +304.384 departure dives at no more than +48.151 with B. The −298.343
departure retains considerable backward speed in the dive but still moves
uphill. These finite JP controller checks leave earlier turns and other
input histories open.

## Replay

Run `pin_late_inputs.py` with the workspace JP Wafel Python from the
workspace root, once per option. Use `--upper` for the arch replay and
65 air directions, `--menu` for the 17,230 input schedules, and
`--sticks` for the 262,144 one-poll stick trials. The fast replays use the
local fast44 movie and `build/pss-tyler/drop-direction/paths`, plus
`pinReturn.pads` and the prefixes from `rory_approach.py`.

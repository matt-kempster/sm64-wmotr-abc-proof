# Which part of the two-reset route actually works?

**The ending works from a supplied descent. No controller history from the window warp has put Mario into it.** We tested both parts separately. The [calculator](twin-cuboids.md) tells us where to look and the [entry checks](twin-entry.md) explain why reaching the right coordinates can still fail.

## How does this compare with breaking the box and coming back?

| Question | Break the box and return | Two timer resets at nim’s T11 |
| --- | --- | --- |
| What can the controller do from the window? | Break the box with a rollout, leave its star waiting, climb 640.460 units and come back directly underneath. | Reach the first landing coordinates from the upper pillar. A different trip from 982 visits the same floor at high speed, heading east in deceleration. |
| What fails on a real return? | The second rollout peaks 0.484 units from center horizontally and 31 too low. The stair punch gives freefall too far from the star. | The pillar arrival is an ongoing slide at +65.946. A fresh landing in the example carries +307.640 into the next movement. |
| What works after supplying one flight? | A descent onto pillar 1393, a relaunch and a rebound on 1585. All 675 tested starts with inherited A collected the waiting child. | A descent onto 1510, an immediate relaunch through T11 and a second relaunch on 1033. All 352 in-box trials in the initial JP comparison with inherited A broke the box and collected its child. |
| What would change the verdict? | Supply lift in the pickup area or a sufficiently fast fall onto 1585. | Connect a fast slide to a fresh launch, possibly entering the sequence later on 1033. |

The [two-visit replays](two-visits.md) even reach the exact western rebound position on 1585. Mario gets there on the ground at −97.811 with zero upward speed. The successful example leaves it in the air at +214.004 with +37.5 upward speed. Neither a closer aim nor another ordinary rollout resolves that discrepancy. [Rocq checks the ordinary rollout exits](two-visits.md#can-the-rollout-turn-into-a-ground-pound). Even at a height where a fresh ground pound would work, that action does not read Z while airborne. It takes a separate interruption, elevated landing or other source of lift.

I’d prioritize T11 if we want a complete run. There are several stages to try joining and the last two launches keep real airborne steering. The two-visit route has the stronger uninterrupted demonstration to date. In the [research order](route-priorities.md), T11 is first at 1–3% and the finish-room family containing the two visits is tenth at 1–2%. Those are subjective judgments about a full run. The number of successful supplied cases does not estimate the odds of reaching them.

## Test A. Reach the corner by controller

We replayed the archived pillar climb from the PSS window warp. The JP Wafel model uses the existing castle setup before the warp. Kieran’s opening and the rest of the controller history are unchanged through sample 2175. No movement fields are supplied in PSS. Mario is on floor 1510 at (993.0001220703125, −2369.000244140625, −5614.00146484375), facing −26552, stored slide yaw −14225, slide timer 5. The camera yaw is 8991.

Every one of the **65,536 raw stick pairs** on the next input with inherited A alone left Mario sliding on floor 1511. The minimum and maximum speeds were +64.45895385742188 and +66.91205596923828. The upper end agrees with the calculator. The [separate Rocq bound](../proofs/TwinPillar.v) for an ordinary slide from the recorded components is below +70 even when the camera changes.

| Stick at 2176 | Forward speed | Action and floor | Result with the next 174 recorded inputs |
| --- | ---: | --- | --- |
| (9, 60) from the demonstrated finish | +66.153999 | Butt slide on 1511 | No box break or pickup |
| (−127, 110) attaining the maximum | +66.912056 | Butt slide on 1511 | No box break or pickup |

**Independent JP ROM comparison.** Mupen64Plus used stage select for entry, then only controller input. In each of those two runs, all 2,317 observations from sample 34 through 2350 matched Wafel for action, signed forward speed, X, Y, Z, floor height and facing. Floating-point fields were compared as binary32. The runs share their prefix. These comparisons do not independently verify the camera, object identities, all 65,536 inputs or the supplied tests below.

## Test B. Supply the descent once

After the common 654-poll opening in JP Wafel, we supplied the movement state at update −3 once, then used only the recorded controls. The comparison uses a separate prefix for each A history, with no fresh A press. Neither unchanged prefix collected. The observer checks the yellow box at X −6385, Z 5770, follows the spawned child by its parent, then checks that the game marks this child as the collected object.

| Start | Tests per A history | Both resets | Exact comparison at +3 | Pickups with A held | Pickups with A up |
| --- | ---: | ---: | ---: | ---: | ---: |
| 50 linked X/Z pairs, 3 heights, 2 speeds | 300 | 300 | 262 | 300 | 0 |
| Six other pairs, same heights and speeds | 36 | 36 | 0 | 36 | 0 |
| Facing endpoints and both stored yaws at the reference pair, 2 heights, 2 speeds | 16 | 16 | 8 | 16 | 0 |
| One vertical float below or above the interval, reference X/Z and speed | 2 | 0 | 0 | 0 | 0 |
| Unchanged control | 1 | 0 | 0 | 0 | 0 |

The reset and comparison counts agree between histories. The +3 comparison covers X, Y, Z, speed, facing and stored yaw. It checks neither the full camera nor the whole game state. In all 352 in-box tests with inherited A we saw the same 903/1034 pair in the first quarter, two fresh launches, the box breaking on +62, the child on +71 and its pickup on +174. With A up, Mario still made both resets but missed the break through +184. Other input sequences remain open.

### Why matching all six fields can discard good starts

Raising the reference start by just one unit, from Y −2270.000244140625 to −2269.000244140625, leaves the first launch coordinates unchanged. The camera yaw there changes from 13963 to 13954. The same next stick now gives +303.532349 in place of +303.531158. At the second launch Mario has +302.047760 in place of +302.046539. He still collects at +174. In the initial sample **82 of 352** successful held-A trials differ from the six reference values at +3. The exact links are useful for reproducing an example, and a looser test is needed to find other solutions.

## Reproduction

Run from the workspace root with the existing JP setup. The archived controller comparison expects the project’s `build/pss-tyler/bidirectional/timers/forward.json`. The supplied comparison uses the recorded stick sequence in the project and no input movie.

```powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$f = "$p/instrumentation/fast-reset"
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$f/t11_replay.py" --sweep
& $jp -B "$f/t11_prepared.py"
wsl.exe -d Ubuntu-24.04 -- bash "$f/t11_replay.sh" recorded fastest
```

For each new capture, use `& $jp -B "$f/t11_replay.py" --compare recorded "$p/build/t11-checks/recorded.<run>/states.csv"` with the directory printed by the script, then repeat for `fastest`. The local recorder, ROM, input data and raw captures remain outside version control. [Controller replay](../instrumentation/fast-reset/t11_replay.py) · [ROM comparison](../instrumentation/fast-reset/t11_replay.sh) · [Supplied starts](../instrumentation/fast-reset/t11_prepared.py).

Credit to nim for identifying T11, Kieran for the files and opening inputs, and BBMaths for working backward from pickup volumes.

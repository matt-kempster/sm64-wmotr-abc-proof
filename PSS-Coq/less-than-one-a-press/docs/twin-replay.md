# Which part of the two-reset route actually works?

**The ending works from a supplied descent. No controller history from the window warp has put Mario into it.** We tested both parts separately. The [calculator](twin-cuboids.md) tells us where to look and the [entry checks](twin-entry.md) explain why reaching the right coordinates can still fail.

## How does this compare with breaking the box and coming back?

| Question | Break the box and return | Two timer resets at nim’s T11 |
| --- | --- | --- |
| What can the controller do from the window? | Break the box with a rollout, leave its star waiting, climb [680.066 units west](west-rhythm.md) or 646.004 east and come back underneath. | Reach the first landing coordinates from the upper pillar. A different trip from 982 visits the same floor at high speed, heading east in deceleration. |
| What fails on a real return? | The [east rollout](rollout-height.md) peaks 0.484 units from center horizontally, the west backward rollout 1.775. Both fall 31 short vertically. The stair punch gives freefall too far from the star. | The pillar arrival is an ongoing slide at +65.946. A fresh landing in the example carries +307.640 into the next movement. |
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

## Six slices through the entry cuboid

In JP Wafel, **all 239,976 supplied starts collected the intact box’s own star**. Only 262 matched the six reference movement fields at +3. The checks cover the Cartesian product of 198 binary32 X values and 202 binary32 Z values from the [incoming cuboid](twin-cuboids.md), at three heights and two adjacent speeds. Facing and stored yaw are fixed at −14216, vertical speed −48, airborne butt-slide timer 12, bounce unused and inherited A held. Each trial keeps the same opening and 177 controller polls following the supplied state. We did not exhaust the intervening heights, other cameras or ways to reach these starts.

| Initial Y | Pickups per speed | Exact six-field matches per speed on +3 | Distinct six-field results per speed on +3 |
| ---: | ---: | ---: | ---: |
| −2274.525390625 | 39,996 | 50 | 1,154 |
| −2270.000244140625 | 39,996 | 50 | 1,246 |
| −2269.000244140625 | 39,996 | 31 | 1,827 |

Each row was run at +310.3404541015625 and +310.340484619140625. The [six summaries](../instrumentation/fast-reset/t11-planes.csv) also record Mario in freefall on +59 inside the waiting-star region. In this experiment the box was intact. The [separate climb experiment](t11-return.md) checked collection when the child was already waiting.

## How much can the stick change?

At the reference start, replacing **only the first launch stick** with each of the 65,536 raw pairs left 5,941 with the 903/1034 pair, the 1033 landing and both resets. Following the original controls from those candidates gave [51 pickups](../instrumentation/fast-reset/t11-stick-pickups.csv), all at +174. Their launch speeds ran from +306.099945 to +306.718872. Only one reproduced the full compared motion on +3, including horizontal and vertical velocity, action and floor. Other first sticks may work with other follow-ups or another route.

The [stick calculator](../instrumentation/fast-reset/t11_controls.cpp) checks how to reproduce a particular velocity when the camera changes. It groups the 65,536 raw sticks by adjusted strength and tests each strength against all 4,096 direction bins at each of the four reference movements. The first launch has a matching stick for only 384 of the 65,536 possible camera offsets relative to the stored yaw. Each of the next three movements has one for 63,464 offsets relative to its own reference yaw. These are individual conditions on exact movement, not a joint count of viable cameras. A different launch can still collect.

For the 50 linked X/Z pairs at the highest Y and both speeds, the camera changed enough to miss the reference fields at +3 in 38 of 100 trials. Using the actual camera before each input and the [offline lookup](t11-cuboids.html) restored the exact six fields in all 38. All 100 collected. The same starts already collected without re-aiming. This distinction matters when deciding what to discard in the forward search.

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

To regenerate the six grids, single-stick comparison and corrected-camera check, use the same variables. The ledger checks the local raw results against the tracked tables. The two sweeps are substantially larger than the initial comparison.

```powershell
foreach ($height in 'low', 'base', 'high') {
    foreach ($lane in 0, 1) {
        & $jp -B "$f/t11_plane.py" --height $height --lane $lane
    }
}
& $jp -B "$f/t11_branches.py" 0
& $jp -B "$f/t11_ledger.py"
& $jp -B "$f/t11_reaim.py"
```

For the velocity lookup, run from the PSS project directory under Ubuntu-24.04. The calculator reads project-local tables generated from proof sources. Compare the outputs inside `build/t11-static` to [camera coverage](../instrumentation/fast-reset/t11-controls.csv) and [representative sticks](../instrumentation/fast-reset/t11-sticks.csv).

```bash
node instrumentation/fast-reset/t11_static.js
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -Iinstrumentation/fast-reset instrumentation/fast-reset/t11_controls.cpp -o build/t11-static/t11_controls
(cd build/t11-static && ./t11_controls .)
node instrumentation/fast-reset/t11_view.js --check
```

Credit to nim for identifying T11, Kieran for the files and opening inputs, and BBMaths for working backward from pickup volumes.

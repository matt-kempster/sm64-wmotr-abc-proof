# Could losing one quarter of movement save the 1541 approach?

**No, within the direct airborne approach from the 25 rebound regions.** There really is a way to stop part of a movement without changing action. Mario can bump his head while rising, cancel that quarter and continue with zero vertical speed. The ceiling projections in PSS miss every possible rising position in this family. On the way down, the same kind of interruption produces a wall hit or ends the flight early.

This is a [calculator check](lateinterrupt.cpp) and an audit of the movement handlers. It extends the interpretation of the [wall-push result](latepush.md) under the same static geometry, inherited A, normal gravity and ordinary movement assumptions. It adds no Rocq theorem and makes no claim about controller access. The two surface tables agree. The alternate table remains a numerical experiment.

## What a wall can actually do

The line numbers below refer to the local SM64 decompilation under `src/game`.

* **Ordinary wall push.** In `mario_step.c` lines 397–410 and 482–500 the game pushes Mario's upper and lower body before querying the floor. It stores a wall hit only if the selected normal differs from his facing by more than 0x6000 (135 degrees). Either way it accepts the new coordinates. During freefall a lower wall alone can trigger a failed ledge check, which also accepts the entire position and returns no hit (471–480). The wall calculator already allows these displacements.
* **A hit on one quarter followed by a graze.** The last nonzero result sticks until the end of the update (610–638). A later graze can change the wall reference, but it cannot erase a stored hit. Airborne butt slide then enters backward knockback (`mario_actions_airborne.c` 1435–1467). Freefall may also reflect facing and enter the wall-kick window (388–427). With no fresh A press the window provides no high-speed movement. A direct bonk without a wall reference also goes to knockback at high speed. The first backward knockback movement sets speed to −16 (1097–1103, 1147–1167, 1309–1351).
* **A hit followed by landing in the same update.** Landing overwrites the hit, even if it came from a missing floor. Accepted quarters still count as normal movement. The calculation below tests whether any quarter can instead be canceled.
* **Other actions.** Freefall allows B for a dive, capped at +48, or Z for a ground pound, which stops horizontal movement (`mario_actions_airborne.c` 525–548 and 918–935, `mario.c` 855–860). A successful ledge grab can reset yaw. Releasing sets −8 and climbing stops movement (`mario_actions_automatic.c` 490–506 and 531–594). None supplies another steerable airborne update at the required +288.390625 to +292. A ground landing and a new launch would be a separate route.

## Where a cancellation would need to happen

**On the way up.** The rising-ceiling branch in `mario_step.c` 446–457 is the exception that can preserve the action. Even the largest rebound (+37.5) is falling by the eleventh subsequent movement under ordinary −4 gravity. For all 25 regions in the [86 timing cases](late1541.csv), grant every nonnegative vertical velocity through each movement's ceiling, all steering within ±513 yaw per update and the prior speed allowances. Include both frame-start wall pushes and both wall passes on each quarter. Across the 1,000 resulting boxes, X stays in [3417, 6670] and Z in [1359, 6106]. Every box misses every static ceiling triangle's horizontal bounding rectangle, expanded by one unit for truncation. This argument considers the first possible rising cancellation.

**On the way down.** A missing floor or a blocking ceiling either lands with the stored floor or keeps X/Z unchanged and reports a hit (`mario_step.c` 414–421 and 459–466). A landing with inadequate clearance also keeps X/Z unchanged (431–443). The only way to preserve this direct approach through such a hit is to land on 1541 in that update. Choose the *last* lost quarter. It can be followed by at most three accepted quarters. Undo those movements and both wall pushes in reverse order from the broad [1541 arrival](late1541.md). Then try the missing movement forward, including both wall pushes. Allow the entire target heading and speed range and ±10 sideways.

| Later accepted quarters | Attempted X, rounded outward | Attempted Z, rounded outward | Tested Y |
| ---: | ---: | ---: | ---: |
| 0 | 1223 to 1613 | −2838 to −2568 | −2112 to 0 |
| 1 | 1207 to 1618 | −2797 to −2613 | −2024 to −1856 |
| 2 | 1195 to 1736 | −2869 to −2516 | −2024 to −1856 |
| 3 | 1195 to 1736 | −2870 to −2516 | −2024 to −1856 |

For zero later quarters, the stored floor must already be 1541. Its height is at least −1944 here. Its last selection, at the frame-start poll or on a later accepted quarter, allows at most 79 below that height before another 75 of descent in the update. The entire arc remains below zero. For the other rows a normal final crossing is at Y −2024 to −1940 before snapping. Reverse at most three quarters of descent, with up to 18.753 units per quarter. The resulting ranges fit inside the displayed tests.

No attempt overlaps a ceiling rectangle. Every integer cell in each attempted query box has a floor at the lower Y limit. Raising the query leaves that floor eligible even if another one takes priority. So the last missing movement cannot occur. This leaves routes with another landing before 1541, different target conditions or different starts outside this test.

## Reproduction

Use Ubuntu-24.04 from the PSS proof directory after the [wall-push prerequisites](latepush.md#reproduction).

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  "$src/lateinterrupt.cpp" -o build/lateinterrupt
(cd ../../../build/pss-tyler/corner-study && "$p/build/lateinterrupt" \
  "$src" "$p/build/spent1541check.log") > build/lateinterrupt.log
(cd build/lift41cast && ../lateinterrupt "$src" ../spent1541check.log) > build/lateinterrupt-alt.log
cmp build/lateinterrupt.log build/lateinterrupt-alt.log
```

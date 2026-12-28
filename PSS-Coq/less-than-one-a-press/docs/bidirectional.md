# Which controller histories reach a working finish?

**[Fresh landings and immediate timer resets](timer-routes.md)** add two T11 checkpoints, a backward airborne speed calculation, action logs, stored slide velocities and JP replay controls. Open `build/pss-tyler/bidirectional/timers/index.html` after following the linked instructions. This version distinguishes an ordinary bounce, braking into B, a first ground movement after freefall and a genuine immediate relaunch. The earlier wall search below remains available.

**[Timed turns into the 1189 exit](exit1507.md)** require the final turn on the selected update. Use **Inspect 1041 or 1045 to 1189** in `build/pss-tyler/bidirectional/exit1507/index.html`. It selects a three-update gap, recovers the ordinary angle requirements, and lets you compare the JP histories that got the right speed, position or heading separately.

**[Outer rail search](outer975.md)** adds a required final turn and separates every recorded push from the wall that turned Mario. Use **Inspect 975 and 976** in `build/pss-tyler/bidirectional/outer975/index.html` for the airborne contact and B comparison. Selecting a different goal clears the final turn field.

**[Follow-up on the 456-unit request](before3668.md)** checks steering before the rear reset. The calculator now has optional movement and final coast limits. The results below describe the original run with those switches off.

The [wall calculator](wall-ranges.md) now works from both ends. Run the instructions below to open **build/pss-tyler/bidirectional/expanded/index.html** offline. Try the 1190 control, then switch to the target on floor 1509. The same controller history that gets through 1042 and 1189 misses the working angle for 1509.

**We still have no controller-only box-star pickup.** The two finish comparisons come from runs that needed assistance. The forward side uses only controller inputs from the PSS warp. The castle approach before the warp is prepared. Kieran supplied the opening recording, nim identified T11 and Rory Coughlan supplied the separate guardrail example.

## How much steering does an action buy?

Pick an input window and a replacement in the calculator. The [JP exporter](../instrumentation/fast-reset/bidirectional-forward.md) replays from the same parent each time. Each row gives the pad, action, floor, facing, direction of horizontal velocity, movement and wall pushes. Facing change is the signed shortest change in 16-bit yaw. Speed cost is the old speed magnitude minus the new magnitude. A reflection can change the sign without consuming all that speed. A negative cost means a gain. The total includes ordinary deceleration and any collision during those updates. Compare with the unchanged inputs to isolate the effect of choosing a different action.

On the upper road, hold inherited A. Press B with (0, 120) on 2103 to enter the airborne butt slide, then hold (−120, 0) on 2104–2107. Mario turns +512 four times, from −24602 to −22554. His speed drops from +273.629425 to +268.424927, a cost of 5.204498 **during the four turns**. Starting the left stick in ordinary freefall on 2103 instead leaves yaw at −24568. The extra steering depends on getting the action first.

The second calculation asks how much *would* be needed. Undo the proposed reflections on every target facing and measure the shortest distance to the actual facing. A reflection reverses a difference while preserving its size. Even if edits are spread over several moves, their total absolute size must cover that distance. Allow up to 2048 per ordinary walking turn and 512 per slide adjustment in this test. These bounds apply only to those edit types. A jump kick, neutral landing, camera change, brake, rollout or action reset has to be checked on its own inputs. A request within budget never creates a state. It goes to the JP queue for testing.

## What was searched

* The forward archive has 476 records for inherited A and 476 for A up, including overlapping prefixes. It covers floor 982 and the upper arch on 1220. For each A history the 3626 sweep tries all 65,536 sticks and retains 448 representatives by visible outcome. That grouping can lose differences in later behavior. There are 77,684 main samples and 3,570 more from 1,020 alternatives at 34 windows. All 81,254 rows reproduced from the saved inputs. Each alternative belongs to its own parent. We never splice together the best position, speed and angle from different runs.
* The two comparison states below use deceleration. At each step the [reverse search](wall-join.js) tries a coast and each of 606 ordinary wall turns. It inverts yaw as `wrap(2 × normal − yaw)`, discards glancing contacts, reverses the speed sign on a turn and adds one to the required magnitude per update. With endpoint tolerance ε and k updates left, the input magnitude must be at least |end speed| + k − ε and at most |end speed| + k + ε. Faster can also miss the contact. For other actions the search checks recorded transitions directly.
* For a turn, intersect the required post-update volume with the triangle bounds enlarged by 170 in X and Z. For Y use [min Y − 5 − 60 − 101, max Y + 5 − 60 + 80] to allow for the upper wall query and support height. For each preceding step enclose the displacement from zero to the full signed speed along the sine-table direction, allowing 200 units per horizontal axis for corrections plus rounding and tolerance, and 404 vertically. These configurable envelopes are assumptions. Overlaps can include false positives and unusual pushes could escape the bounds.
* The search intersects each reverse volume with complete controller samples. A speed, position and yaw match must also pass the [binary32 ground model](wall-ground.js) with four quarter steps and the required turns at the right times. The model recomputes velocity from speed and facing for ordinary deceleration. A ground prediction and a recorded match have separate labels. The [JP validator](../instrumentation/fast-reset/bidirectional-verify.md) reconstructs the history, runs the controls and checks the actual target and the box, child star and pickup. No yaw or speed is written into Mario.

| Assisted comparison with A held | X, Y, Z | Signed speed | Facing | Horizontal / vertical tolerance |
| --- | --- | ---: | ---: | ---: |
| [1509](../instrumentation/fast-reset/front1191.md) | 1221.521851, −2347.378418, −5667.025879 | +316.587463 | −14032…−14017 | 0.001 / 0.001 |
| [1189 exit on 1507](../instrumentation/fast-reset/exit1041.md) | 1903.389282, −2252.484375, −5795.296387 | +315.642700 | −14322 | 0.5 / 1 |

Speed tolerance is 0.00001 around the stored binary32 values. The windows are comparisons to successful setups. We have neither shown every point inside works nor ruled out finishes outside. A-up runs are diagnostics, with their own controls.

## Results for both A histories

The batch ran one through six updates with at most three turns for each assisted comparison. No work cap fired. The offline view starts with inherited A. Select both histories to reproduce these totals. Counts include shared prefixes and different reverse paths through the same state.

| Target | Last walls passing yaw | Also passing space and height | Reverse steps explored | Position and speed matches | Also facing correctly |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1509 | 332 | 40 | 178,446 | 11,984 | 0 |
| 1189 exit | 336 | 32 | 100,122 | 0 | 0 |

For 1189 there was no logged deceleration sample in the narrow signed-speed windows at any of the six depths, even before testing X and Z. Neither comparison matched a recorded action endpoint. On an independent control the search recovered the real 3690 → 3696 continuation from 1190 through 1042 and 1189 at +291.171204, yaw −10089.

The most useful misses came on the way to 1184. These wall orders pass only the loose reverse tests.

| After sample | Actual speed and yaw | Hypothetical next turns | Needed yaw here | Smallest change |
| --- | --- | --- | --- | ---: |
| 3668 | −322.587463, −2582 | 969 → 907 → 900 | −3053…−3038 | −456 |
| 3669 | +321.587463, +8508 | 1027 → 900 | +9042…+9057 | +534 |

One slide adjustment could cover 456 in principle. At both checkpoints the camera request and first-person flags are active. The original inputs and 30 alternatives at each start with each A history gave 124 unchanged endpoints. Mario still turns on 1184 in the first case. The [earlier steering test](before3668.md) found that changing the approach to 1026 alone cannot supply either order. Giving Mario the missing yaw by hand would skip the problem.

In total the validator ran 22 diagnostic cases × 31 continuations. None of the 682 attempts matched the assisted state or collected the box star. All ten original positive controls reproduced, including the real airborne slide. Including alternatives, 76 of those 310 control trials matched. These controls test the tools, not the star.

## What Rocq rules out

[Bidirectional.v](../proofs/Bidirectional.v) is connected to [MainTheorem.v](../proofs/MainTheorem.v). It checks the join law, the lower bound on total steering, and conditional speed and distance inequalities. It also checks these JP and US wall facts for the specific −6647 departure after 1190 and the 1509 yaw window.

* No single ordinary turn works. The only angular two-turn solutions use 913, 923, 1053 or 1054 followed by 824 or 828. Each possible second triangle lies at least 5,411 vertical units above floor 1509. That rules out a local two-turn fix on this road.
* Keeping 1042 → 1189 needs at least 3,928 yaw units of extra steering. One ordinary walking turn and three slide adjustments allow 3,584, short by 344. Skipping both walls without another reflection needs at least 7,370.
* To use 1190 alone with no extra steering, arrive facing −7633…−7618. With two further unit-cost updates a departure at +318.587463 or more is necessary to retain +316.587463. The recorded +297.171204 is short by 21.416260. This is a necessary condition for that plan.

The audit checks the theorems and their assumptions. The JS search, its motion envelopes, the controller catalogue and JP replays remain experimental. No global minimum or universal route exclusion follows.

## Reproduce from the workspace root

First follow the [forward archive instructions](../instrumentation/fast-reset/bidirectional-forward.md#reproduction) including the sweep. Use the same existing mesh, sine table and Rocq wall table as [wall-orders.py](wall-orders.py).

```powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$b = 'build/pss-tyler/bidirectional'
$out = "$b/expanded"
python -B "$p/docs/bidirectional.py" --only-search --forward "$b/extended.json" --out $out
& $py -B "$p/instrumentation/fast-reset/bidirectional_verify.py" build/pss-tyler/into1044/fast44.m64 --forward "$b/extended.json" --candidates "$out/candidates.json" --out "$out/verification.json"
python -B "$p/docs/bidirectional.py" --report --forward "$b/extended.json" --out $out
node "$p/docs/check-bidirectional.cjs" "$out/index.html"
```

The CLI saves the full search and the JP queue separately. Queue every finish match, sample the closest misses and steering requests, and include the known controls. Regenerate verification after any query or archive change. The proof pipeline in Ubuntu uses `bash pipeline/discipline-check.sh --full-build PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Bidirectional bidirectional_checked` from the PSS project directory.

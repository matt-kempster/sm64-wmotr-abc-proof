# A second walk at full speed before 1184

**Mario can take a second aimed walking step and keep exactly the original speed at sample 3668. He arrives one movement late.** With the [direct 14485 opening](front1191.md) and inherited A, the best of these two-walk returns ends 3674 on floor 1503. He reaches 1509 one update later at +315.587463 and yaw +8508. The [assisted finish](../../docs/bidirectional.md) needs +316.587463 and yaw −14032 through −14017 at its particular location. The controller route to nim’s T11 and the box star remains open.

All results here are finite JP controller tests. Kieran supplied the opening recording. The castle approach before the regular PSS warp is prepared. After entry the [script](steering3668.py) supplies only pads, checks A and repeats the experiment with A up. Sample numbers identify the completed update. The two A histories agree on the movement results below unless stated otherwise.

## Which update still accepts a turn?

On the original line, C-up with (9, −31) on 3607 gives a walk at −383.587463, facing −31938. The rear wall resets the facing to zero on 3608.

* **3608, original buttons.** Each of the 65,536 raw stick pairs per A history produced one of two outcomes. 65,311 gave deceleration at −382.587463, yaw zero. The remaining 225 stopped in first person at zero speed and yaw zero. Grouping used action, velocity, position, signed speed and yaw for this one update. Only one representative of each group continued to the finish tests.
* **3609 through 3668.** At each of these 60 starting samples, all 30 [movement choices](controller_transitions.py) followed by the original pads left the motion unchanged through 3674. That is 1,800 tests per A history. Camera options, immediate or delayed C-up, kick, braking, crouch and rollout attempts are included. The standard 3608 menu had only one motion change, stopping with the neutral (7, 0) stick.
* **3607.** C-up with (120, 0) followed by (0, −120) changes the rear position. Mario still faces zero on 3608. Take the 1139 detour and he keeps −322.587463 at 3668 but faces −1856 at X −4062.111, Z −4422.523. All eight combinations of R and the tested C-right, C-left, C-down or no additional C button gave this outcome. These were the only eight camera trials per history with a changed yaw and the original signed speed at 3668.

In total the timing test tried 30 replacements on every start from 3599 through 3668. The camera test tried another 256 combinations on each of 3606 through 3609. Each uses eight camera choices, C-up held or up, B, Z, both or neither and four sticks. Across both A histories these are 6,248 trials, including equivalent outcomes. The script resumes the original schedule by sample and applies the direct finish pads after 3674 until the end of the suffix or exit. None reached the requested finish state, the T11 pair, the box, child star or pickup. The 54 distinct fast changed histories saved for the calculator use one representative per observed 3668 state per history at magnitude ≥306. They were replayed from the saved controller samples.

## Paying for one more walk

An ordinary walk here costs 1.100006 speed magnitude. Deceleration costs 1. The extra walk therefore needs 0.100006 more speed on landing to leave the speed schedule intact. Varying the two airborne sticks on 3602 and 3603 supplied exactly that extra speed.

Use **walking-0174-held** from the walking archive. Keep A held throughout. The buttons column excludes inherited A. Start with the direct line through 3601.

| Sample | Stick | Buttons | What to watch |
| --- | --- | --- | --- |
| 3602 | (−11, −106) | None | Enter the landing |
| 3603 | (−74, −116) | None | Freefall land at −384.787476 |
| 3604–3606 | (−6, −5), (−7, −3), (−4, −6) | None | Stay neutral through the rear contact |
| 3607 | (13, −90) | None | Walk at −383.687469, facing −32281 |
| 3608 | (−120, 0) | C-up | Turn −2048 to +31207 and keep −382.587463 |
| 3609 | (0, −120) | None | Deceleration at −381.587463, yaw zero |
| 3610–3674 | (0, 0) | None | Let the walls turn Mario |

At 3608 Mario is still at Z 6475. The original line has already reached Z 6092.412. The additional walk was spent against the rear wall. The later turns are 1135 → 1007 → 1204 → 1015 → 1201 → 1022 → 1184. The last contact occurs on 3670. At 3668 Mario is at X −103.800, Z −6231.464 with −322.587463 and yaw −2582. At 3674 he is 321.567 horizontal units from the finish comparison. At 3675 he crosses 1509 at X 1205.505, Z −5667.079.

### Coverage and limits

Per A history, nine of 103,586 two-stick air inputs in the grid produced exactly −384.7874755859375. Keeping one per landing position gave three examples. Combining those and the unmodified landing with 15 × 15 walking stick pairs gave 900 tests. All 900 walked twice. At release on 3609, 663 matched the original −381.587463, 221 gave −381.487457 and 16 stopped. Every release faced zero. Moving both walk attempts back one sample failed in all 900 controls. On 3606 Mario was still in freefall land and the tuned approaches dropped from −384.787476 to −377.091736.

The delayed test continued 508 representatives per A history after grouping fast 3609 outcomes by position, speed, action, floor, yaw and camera bits. This selection can miss hidden differences. At 3668 exactly 89 retained −322.587463. Six had taken the 1139 detour. The other 83 reached floor 1503 on 3674 at +316.587463, yaw +8508, still 321.567–326.140 horizontal units from the comparison. No representative reached the T11 pair or opened the box. All 272 saved fast histories across both A histories reproduced from the raw pads.

The original six-update, three-turn [calculator](../../docs/bidirectional.md) found no facing match to either assisted finish in the augmented timing or walking archive. The loose geometry suggested an apparent 22-unit yaw correction for 907 → 1355 → 1189 after 3668. That is only an angle request. JP tested walking-0174, 0283 and 0286 with both A histories and the original continuation plus 30 alternatives each. All 186 still turned on 1184 and reached floor 1503 facing +8508. No angle was supplied to Mario.

## Reproduction

Use the workspace root after generating the [forward catalogue](bidirectional-forward.md#reproduction). Run the walking search before the early comparison so the latter can read its landing inputs. The generated files stay in the local build directory.

```powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$script = "$p/instrumentation/fast-reset/steering3668.py"
$movie = 'build/pss-tyler/into1044/fast44.m64'
$b = 'build/pss-tyler/steering3668'
& $py -B $script $movie
& $py -B $script $movie --sticks
& $py -B $script $movie --walk
& $py -B $script $movie --early
python -B "$p/docs/bidirectional.py" --only-search --forward "$b/forward.json" --out "$b/search"
python -B "$p/docs/bidirectional.py" --only-search --forward "$b/walk-forward.json" --out "$b/walk-search"
& $py -B "$p/instrumentation/fast-reset/bidirectional_verify.py" $movie --forward "$b/walk-forward.json" --candidates "$b/walk-search/candidates.json" --out "$b/walk-search/verification.json"
```

Each calculator archive starts with the same 56 original histories. The two sets of new samples are in `new.json` and `walk-new.json`. Do not count the shared originals twice. Narrower geometry filters can remove the 22-unit suggestion before JP validation.

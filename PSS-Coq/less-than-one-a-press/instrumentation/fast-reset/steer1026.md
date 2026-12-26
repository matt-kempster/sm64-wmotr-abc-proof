# Can we steer west out of 1184?

Yes, on a second visit. Mario is already too slow for our current target and almost all his motion points uphill. No tested controller line connected to nim's T11 or the box star. A speed magnitude of 306 is a search threshold here. Lower-speed routes remain open.

## What happened in JP

The eight named cases in `steer1026.py` start from the existing entry replay. The table shows selected results with inherited A. Repeating them with A up gave the same displayed values. Fixed camera sample numbers exclude 13 menu polls. Negative X velocity means west.

| Line | Sample and place | Speed | Facing | X velocity | Z velocity |
| --- | --- | ---: | ---: | ---: | ---: |
| direct | 3674 on 1509 | +316.587 | +8508 | +230.290 | +217.242 |
| wide | 3682 at 1184 | +306.000 | +5434 | +152.051 | +265.550 |
| fixed | 3718 at 1184 | −269.823 | +32053 | −18.611 | +269.180 |
| loop | 3719 at 1184 | −269.784 | +32053 | −18.608 | +269.141 |
| west | 3713 on 1509 | −275.884 | +23321 | −217.231 | +170.066 |
| early | 3682 on 1509 via 1136 | −305.365 | +29856 | −84.150 | +293.541 |

Watch the two visits separately on `fixed`. Use the fixed camera with batch2-2927, hold R on 3607–3625 and tap C-up with (−123, 26) on 3626. After 1026 on 3685, the first 1184 departure on 3689 has +183.122 X velocity. The loop through 1035 → 1192 → 1038 → 1191 → 1038 → 1192 → 1035 spends another 29 updates to get back to 1184. Mario then returns to 1026 on 3722. The ordinary camera line `loop` reproduces this weak westward exit.

For a stronger westward turn, play fast44 through 3625 and tap C-up with (−57, −114) on 3626, then (0, −120) and center. This `west` line turns east at 1184 and comes back through 1037 and 1190, reaching floor 1509 at X 1415.746, Z −5555.652. The faster `early` bypass is still far from the working position at X 1221.522, Z −5667.026. Its Z is −5326.299.

## Where steering works

On five lines (direct, wide, west, fixed and loop), 30 movement alternatives at nine times with both A histories gave 2,700 trials. Starting at the first 1026 push or either of the two preceding samples, or on the target sample or one earlier, all 1,500 trials matched the baseline motion through target +2. Earlier changes at 3603 and around C-up affected movement. From 3658 onward no trial reached magnitude 306 with both camera bits clear or entered high-speed air. No box or pickup event occurred in the tested windows.

On `west`, change the action on 3626 and try center plus 64 angles at four radii. Walking, delaying C-up, B + C-up and four Z + C-up braking delays into B gave 3,598 trials across both A histories. All three observed updates from the aim input onward stayed in grounded butt slide. With inherited A and C-up delayed to 3627, steering on 3628 changed X velocity from +169.182 to +200.356 across the grid. Horizontal speed was 346.533–360.972 on that update and only 97.183–97.232 one update later.

## Ground calculator and replay

The calculator screened 133,342 archived starts plus 1,248,369 projected last walks under uninterrupted deceleration through 3795, stopping on a drop, unsupported step or pre-update speed magnitude below 260. Counts include repeat visits and starts. Among 37,005 modeled turns at 1184, all 11,243 at magnitude 306 or above went east (6,874 at travel yaw +5434 and 4,369 at +8508). Of 2,324 westward turns, none had 1026 as the immediately preceding modeled turn. This finite check leaves other input histories and other actions open.

[A C++ cross-check](recheck_turns.cpp) reproduced the counts with the JP ground model. It also checked the [1193 approach](west1193_rory.md) separately for each A history. Of 161 starts, 96 turned on 1193 and then 1188. The 329 observations in the corner region included 150 drops and no downhill motion. The two calculators share the input records and geometry, so any error in those inputs could affect both.

From the workspace root, use the existing local wall-orders.html, bend1200, fixed-r, joint3603 and drop-direction data under build/pss-tyler. Use the project's JP Wafel Python for the replays.

```powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
node "$f/steer1026.cjs"
node "$f/steer1026.cjs" --walk
& $py -B "$f/steer1026.py" $movie --menu
& $py -B "$f/steer1026_slide.py" $movie
```

After generating the west1193 tables, run this from the workspace root in Ubuntu-24.04. The local corner-study directory supplies the JP surface table.

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/recheck-wsl
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/recheck_turns.cpp" -o build/pss-tyler/recheck-wsl/turns
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=4 ../recheck-wsl/turns
```

# Controller returns through 1201

**The correct +329.697815 can reach 1201 in JP.** The closest tested turn at that speed still needs 31.303 units in XZ and +2214 yaw units (12.16°) to match the comparison X −1475.68677, Z −5293, yaw +20616. The straight rear reset has no steering input there. None of these runs demonstrated a T11 launch.

[JP replays](bend-inputs.py) start from the ordinary warp after the prepared castle approach, Kieran’s opening and the floor 982 charge. All eight fixed trials agree for inherited A and A released throughout on the 683 checked updates after C-up, comparing position, facing, speed, floor, action and ordered pushes. Neither mode adds an A press. nim identified T11.

## Timing and progress

For **193** use [fast44](../air-1044/starts.py) through 3606 with (−58, −117) on 3602, then C-up with (12, −43) on 3607, (0, −120) on 3608, then center. Mario turns on 1135 → 1007 → 1204 → 1015 → 1201. At 3661 he is on 1476 at (−1468.375732, −2849.994629, −5323.437012), +329.697815 and yaw +18402. He touches 1026 and 1022 on the same movement at 3665. The turn gives −2582 yaw. The 1184 reflection on 3669 returns +8508.

| Trial | Sample | Event | X | Z | Speed | Yaw |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 7562 | 3661 | Closest tested 1201 | −1470.940 | −5312.761 | +328.856262 | +18402 |
| 14233 | 3674 | Closest via 1184 with ≥ +316.697815 | 1228.169 | −5668.280 | +316.783875 | +8508 |
| 136 | 3674 | Exact-speed example | 1223.737 | −5667.189 | +316.697815 | +8508 |
| 7562 | 3676 | Two movements later | 1647.175 | −5237.820 | +313.856262 | +8508 |
| 32577 | 3683 | Turn on 1041 without turning on 1184 | 1391.574 | −5011.520 | +307.280823 | +15956 |

Trial 136 changes only the C-up stick from trial 193 to (10, −61). Compared with the [older route](window1190.md), trial 14233 reduces the distance to the X 1410–1620, Z −5054 to −5005 rectangle from about 641.0 to 640.6 at sample 3674. These distances use the bounding rectangle of the comparison region. Reaching the rectangle alone would not suffice.

For trial 32577 use fast44 with (−10, −125) at 3602. Walk with (−11, −118), (−123, −121), (−119, −97), (−128, −86), (−113, −62) from 3607, C-up with (−48, −123) on 3612, then (0, −120) and center. The turns are 1136 → 1009 → 1200 → 1192 → 1037 → 1188 → 1041. Mario pushes on 1201 repeatedly before turning on 1200. He reaches 18.426 units from the rectangle after 1045 → 1041 contacts, already moving east. The next turn is 1187.

## Scope and reproduction

The [ground model](bend-inputs.cpp) uses yaw zero at the rear reset after a JP check of the first deceleration action. It stops on unsupported movement, a drop, a 903 → 1034 or 1038 upper query, speed magnitude below 280 or 110 steps. The 1,400 seeded approach trials vary air sticks and one, two, three, five or six walking updates including the C-up update. Filtering and grouping by rear X and speed yields 44,113 starts. Of the 1201 turns, 7,375 face +18402 and 617 face +7374. The earliest 1201 → 1026 turn occurs 58 movements after C-up. The only 1184 turns face +8508 or +5434. A separate overlapping test at the exact speed varies camera timing and the final walking stick. Of 257 starts, 215 turn on 1201, all at +18402. Neither screen finds the T11 pair. These finite checks exclude no other routes. Only the eight selected inputs were followed in JP beyond the first deceleration check.

Use the [guide variables](../../docs/guide.md) in the workspace.

```powershell
$study = "$pss/instrumentation/fast-reset/bend-inputs.py"
& $python -B $study $movie
$out = "build/pss-tyler/bend-inputs"
New-Item -ItemType Directory -Force $out
& $python -B $study $movie "$out/starts"
& $python -B $study $movie "$out/exact" camera
```

With the existing [surface dump](../late-1042/search/README.md) in Ubuntu-24.04 run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include \
  "$study/bend-inputs.cpp" -o build/pss-tyler/bend-inputs/screen
cd build/pss-tyler/corner-study
../bend-inputs/screen ../bend-inputs/starts
../bend-inputs/screen ../bend-inputs/exact
```

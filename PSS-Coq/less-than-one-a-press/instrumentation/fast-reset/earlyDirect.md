# Six direct takeoffs from 1597

**All six supplied starts can match the target velocity in the calculator. Every match overshoots the corner.** No sampled flight made first ground contact with 1541. This search tests the direct alternative to [bouncing on 1591](early1591.md), for which the useful landing on 1541 happens later.

[Twelve JP replays](direct_jp.md) checked these supplied starts with raw stick inputs. The calculator matched every measured update when given the observed stick angles.

## What we tested

The [calculator](earlyDirect.cpp) starts at the six airborne outputs labeled `unforced 2` in the local `fresh14tight2.log` from the [fourteen-floor study](../../docs/rebound14.md). The inputs on 1597 are supplied, with no demonstrated controller access. Each flight starts with vertical speed zero, a fresh timer and an available bounce. It ends at the first landing, a disruptive wall hit, a missing floor, a ceiling conflict or the last eligible quarter.

The direct flight reaches the accepted unsnapped Y range of −1965…−1940 on just two quarters. On movement 33 quarter four, Y ranges from −1945.887 to −1944.660 across the six starts. On movement 34 quarter one, it ranges from −1964.637 to −1963.410. The previous and following quarters are outside the range. Actual contact still requires a floor.

All 4,096 ideal full-strength table directions stay airborne on the first movement of every start. The program checks those positions, speeds and headings against the existing `Air::test`. Some sampled histories hit a wall head-on as early as movement four on the +330 approaches and movements five or six on the +350 approaches. Other paths pass those walls. Both +330 starts also produced airborne slide rebounds elsewhere on movements 33 and 34.

## Where the closest flights went

Distances below are horizontal units from (1500, −2776). Each entry is the best sample with the corresponding action and velocity on that quarter. The intended region is X 1489…1512 and Z −2788…−2765. The two searches use the [freefall and aligned flight targets](pin_feed_actions.md).

| Supplied speed and yaw on 1597 | Freefall 33 q4 | Freefall 34 q1 | Air slide 33 q4 | Air slide 34 q1 |
|---|---:|---:|---:|---:|
| +330, +32000 | 783.22 | 800.05 | 752.89 | 899.87 |
| +330, +32256 | 785.91 | 794.96 | 784.76 | 877.72 |
| +350, −32000 | 1006.61 | 1046.90 | 1000.70 | 1085.28 |
| +350, −31744 | 1031.52 | 1073.48 | 1031.42 | 1104.83 |
| +350, −31488 | 1065.11 | 1118.26 | 1079.31 | 1138.22 |
| +350, −31232 | 1080.59 | 1133.76 | 1078.79 | 1170.27 |

Freefall needed speed +288.390625…+291.5, facing −23600…−23505 and rightward speed +9.5…+10. The search saw 27,091 velocity matches at 33 q4 and 38,069 at 34 q1. The largest Z among them was −3296.4, about 508 units beyond the intended region. The nearest switched to freefall on movement 33 and reached X 1059.481, Y −1944.667, Z −3423.594 with +289.320 speed and yaw −23518.

Staying in airborne butt slide required speed +290.5…+292 and facing −23248…−23201 with zero sideways speed. There were 19,191 and 11,613 matches respectively. The nearest was X 1192.853, Y −1944.667, Z −3463.386 with +291.720 speed and yaw −23211. Even on a successful direct contact, the unused bounce and 1541's floor normal Y of 0.995059 make a rebound the expected result. The prepared immediate grounded slide needs the earlier bounce spent.

These counts measure attempts before merging cells, so they may repeat the same state. Both searches allow ideal full-strength directions relative to current facing. They reuse the game's timer condition in the calculator and do not choose a transfer time manually. The algorithm groups paths by 22 × 22 horizontal cells, 96 yaw units and action. It ranks one representative per group using a steering and speed estimate plus the predicted miss along a simple arc. Both ranking and pruning can discard a successful path. The search leaves smaller stick magnitudes, different actions and other incoming states open.

## Reproduction

Run from PSS-Coq/less-than-one-a-press with the local surfaces export. The first run uses 32 directions per movement and ranks only by speed and turn allowance. Its nearest velocity matches were 942.55 in freefall and 917.46 in airborne slide. The second run uses 64 directions, 10,000 retained representatives and the arc estimate. It produced the table.

```sh
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/earlyDirect.cpp -o build/earlyDirect
calculator="$PWD/build/earlyDirect"
cd ../../../build/pss-tyler/corner-study
"$calculator" 2048 4000 0
"$calculator" 1024 10000 1
```

Each `directions SPEED INPUT_YAW fall t33` line gives the 33 full-strength stick offsets for the closest matching freefall sample in that row, starting at the first air update. Add each offset to the current facing before the update. The preceding line's `switchN` gives the first freefall update. The `slide` and `t34` lines use the same convention.

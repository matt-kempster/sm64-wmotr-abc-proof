# Matching the east retreat in stomach slide

**Mario can reach all three earlier approaches in stomach slide.** A single unit of stick X at sample 6302 removes the last position discrepancy. The game then reproduces the measured movement of all 13 east butt-slide alternatives with Mario on his stomach, five samples later.

The distinction matters on a drop. Stomach slide can go directly into freefall, which checks for ledges. Butt slide goes into airborne butt slide, which skips the check. The controller histories here satisfy the action requirement **before** a potential drop. They never produce that drop.

## How to get there

1. Follow Kieran’s opening from the PSS window with A already held. The [JP calculator](../instrumentation/fast-reset/belly_inputs.py) checks the rollout box hit on 4245 and the waiting star on 4254.
2. Follow the [stomach-slide climb](rail-783.md). Take the extra walking update with (72, 30) on 4447. Press B with the stick centered on 4448 for a jump kick. Mario enters freefall land on 4458 and stomach slide on 4459. Keep the existing adjustments on 6281–6300.
3. On **6302**, replace (−50, 109) with **(−49, 109)**. Leave the rest of the stomach climb as recorded. By 6305 the position is exactly (−5895, −4056.58740234375, −1539.5001220703125). Without the change, Z is −1539.5006103515625. The change eliminates a difference of 1/2048.
4. For the charged trajectory, continue through 6645 and play [turn784_charged_gain.csv](../instrumentation/fast-reset/turn784_charged_gain.csv) five samples later than its labels. Its first row, 6641, goes on 6646. For the other trajectory, continue through 6697 and put the first row of [steer784_streak.csv](../instrumentation/fast-reset/steer784_streak.csv) on 6698.

The [controller table](../instrumentation/fast-reset/belly_inputs_windows.csv) records these three approaches, all 46 transferred one-poll windows and a fresh replay of the 21 original stomach windows. The last 21 rows have no butt-slide sample. They use the original stomach climb and the unshifted controls from their respective files after 6636. The stick columns describe the poll *into* the listed position.

## What is identical?

The check compares 405 samples on the main climb, 6300–6704 against 6305–6709, and 1,143 samples on the 13 alternative continuations. All 1,548 pairs agree on X, Y, Z, signed speed, facing, XYZ velocity, camera yaw, floor number and height, wall, stored slide velocity and yaw, and the ordered list of wall contacts. This comparison does not assert that the entire game state matches. In particular the actions are deliberately different.

The [previous calculation](ledge-histories.md) identified 67 route and sample combinations where every raw stick would fit a grab **if the next movement used freefall**. Twenty-one were already on stomach slide. The other 46 now have matching stomach-slide arrivals as well. This count includes repeated positions across different input histories.

## What happens on the next poll?

The [three earlier leads](ledge-lead.md) ask for a grab five or nine airborne quarters later. In the calculator the converted lines have the correct positions, speeds and angles for that comparison. They are grounded with zero Y velocity.

| File | Original sample | Stomach sample | Signed speed | Facing | Next stick tried | Next action |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| Charged | 6683 | 6688 | −30.551611 | −30493 | (−7, −79) | Stomach slide on 1404 |
| Charged | 6684 | 6689 | −31.598148 | −29981 | (16, −72) | Stomach slide on 1404 |
| Streak | 6738 | 6743 | −23.375423 | −28484 | (32, −68) | Stomach slide on 1404 |

At 6688 Mario is at X −5891.3134765625, Y −4018.177734375, Z −1912.034912109375, with camera yaw −20548. The first stick sends him along 784 with his feet on the road. The next floor is still 1404.

Trying all 65,536 raw signed-byte stick pairs with inherited A alone after each of these starts gives **196,608 stomach slides on 1404**. All retain `INPUT_ABOVE_SLIDE`. Every one of the 786,432 measured quarters has a wall contact, so the first attempted point and the last corrected point are both available from the game calculator.

| Stomach start | Largest intended change per axis, cells | Largest corrected change per axis, cells | Largest corrected horizontal distance, rounded up |
| ---: | ---: | ---: | ---: |
| 6688 | 7 | 7 | 6.243238 |
| 6689 | 7 | 7 | 6.509439 |
| 6743 | 6 | 6 | 5.567447 |

The 46 transferred windows got a separate button check. For each we tried 13 stick probes and all eight combinations of B, Z and C-up. All 4,784 cases keeping A held and another 4,784 releasing A on that poll stayed in grounded stomach slide with the slide flag set. Releasing A on that last poll still uses the same inherited-A history.

## How much movement is available across the approaches?

For all 6,192 quarters of the matched stomach-slide histories, we also computed a conservative bound. This includes updates away from a wall, where there may be no logged coordinates for individual quarters.

* On these dry slide floors, `update_sliding_angle` sets the signed speed magnitude from the velocity that enters the ground step. No sample has magnitude above 100. A wall can change the stored components after the step, so the script uses the magnitude from before the reflection. The largest magnitude is 47.277676 on sample 6720 of the shifted charged line.
* `perform_ground_step` moves each horizontal coordinate by its velocity component times the floor’s Y normal divided by four. Allow one quarter of the entire speed on either axis plus 0.01 for rounding. In this coordinate range the single-precision addition costs less than 0.001, leaving room for the normal, products and speed calculation.
* Include the measured offset from the last support to action execution on the first quarter. The largest offset was 0.00048828125. For corrected motion add the absolute net push for that axis from the wall log.

| Measured family | Intended bound per axis, rounded up | Corrected bound per axis, rounded up |
| --- | ---: | ---: |
| 1,548 matched updates | 11.830 units, 12 cells | 20.836 units, 21 cells |
| 46 arrivals at the one-poll windows | 9.505 units, 10 cells | 16.561 units, 17 cells |

Some suffixes continue downhill beyond the [rail scan](ledge-cells.md). Of the 1,548 endpoints, 1,370 lie inside that scan, and 1,361 are at least 84 cells from all edges, enough for four corrected quarters of 21 cells apiece. The three earlier starts and all 46 transferred windows fall inside that smaller region.

These results cover the measured histories. A changed approach before reaching the wall, a larger correction or an interruption that changes support could give different motion. The script supplies no pose or action in PSS. It uses the existing castle-window launcher and branches only from checkpoints calculated by the corresponding controls. This is JP calculator evidence.

## Reproduce

Use the project’s JP calculator Python from the PSS project directory. For the optional target and family comparisons generate the tables from [the earlier history check](ledge-histories.md) first. The basic comparison needs only the verified input stream in `build/climb-continuous.csv` and the repository's stick tables.

```powershell
$jp = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B instrumentation/fast-reset/belly_inputs.py --targets --family --rows build/belly_inputs_windows.csv
& $jp -B instrumentation/fast-reset/belly_inputs.py --deep
```

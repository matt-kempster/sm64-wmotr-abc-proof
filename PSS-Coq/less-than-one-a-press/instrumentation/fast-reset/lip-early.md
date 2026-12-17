# Aiming the first walk after a flat kick landing

**Changing the approach at 3602 lets Mario take a jump kick onto flat ground, aim one walking update and reach wall 1189 without a new A press.** One route gets the desired −14033 facing six updates after 1189. Another reaches 1189 within 0.106 horizontal units of the [6249 comparison](../bypass-1192/road-west.md) at a different facing. Both are slower than the demonstrated finish.

## The exact angle

The [JP replay](lip-early.py) uses the ordinary window warp from the prepared castle approach, Kieran’s opening and the floor 982 charge. Use the [fork inputs](fork-kick.py) through 3606 with (−12, −83) replacing 3602. Hold A from before entry. Walk 16 times toward a camera-adjusted target 8192 yaw units below current facing. Use C-down with (−109, −124) on 3623 and B+C-up with (65, 91) on 3624. Aim backward relative to facing for the rest of the kick. Center on 3635–37. Use C-up with (13, −28) on 3638, then (0, −120) and center thereafter. The replay prints every pad from 3602.

| Sample | Event | X | Z | Speed | Facing |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3623 | Walk on 1790 | −7498.990 | 4168 | −366.184 | −1054 |
| 3634 | Kick lands on 1790 | −7097.771 | 4168 | −356.818 | −1054 |
| 3637 | Last landing update | −6988.160 | 4168 | −356.818 | −1054 |
| 3638 | Walk on 1783 | −6864.832 | 4147.536 | −355.718 | −1637 |
| 3639 | Deceleration on 778 | −6777.331 | 3798.428 | −354.718 | −1637 |
| 3701 | 1190 | 1703.377 | −6134.122 | +292.718 | −7149 |
| 3707 | 1189 | 1863.067 | −5863.603 | +286.718 | −10591 |
| 3713 | 1190 | 1740.290 | −6071.592 | +280.718 | −14033 |

The turning walls are 1139 → 1061 → 1209 → 1055 → 1014 → 1200 → 1190 → 1037 → 1189 → 1037 → 1190. Each of the last two pairs changes facing by −3442. At the desired angle Mario is 293.142 units from the comparison point and 31.974 short of its demonstrated speed. With A up the same pads give moving punch on 3624 and walking at −238.184 on 3639.

## Moving the turn

Omit C-down, re-aim the kick sticks for the changed camera, and use (14, −31) with C-up at 3638. Mario now carries −1725 into deceleration at −354.716. On 3707 he turns on 1189 at X 1889.253, Z −5819.243, speed +286.716 and facing −10503. Compared with 6249 he needs 25.976 more speed and 3530 fewer yaw units. Matching the location does not establish a pickup.

Other replay examples include a final walk on the narrow flat strip itself. With (−110, −126) on 3623 and (14, −53) plus C-up on 3638 Mario walks on **776** at X −6815.640, Z 4084.351, speed −355.717 and facing −3031. He keeps the angle onto 778 at −354.717, turning on 1140 → 1000 → 1193. In a separate 1,872-kick test none ended the eleventh update in landing on 776 or 777. Of 209 subsequent walks on 776, 117 retained their angle into first-person deceleration. The nearest such facing to −1637 was −2801. No walk ended on 777 in this set.

## Scope and reproduction

Two JP batches vary the earlier stick and both walk targets without the extra C-down tap. Retain a changed facing on the walking step and the same facing in first-person deceleration below −340 through the mouth. Deduplicate position, speed, facing and floor within each batch. There are 4,542 and 3,629 starts with possible overlap. The [ground screen](lip-early.cpp) follows deceleration up to 3750, a departure from supported motion or speed magnitude below 260. It found no 903 → 1034 or 1038 upper-wall pair. The fastest modeled positive 1189 turn at +289.718, yaw −4224 was replayed in JP. These are finite tests outside Rocq and leave the complete route to nim’s T11 open.

Use the [guide variables](../../docs/guide.md) from the workspace. The first command checks the six fixed examples. The others reproduce the optional screens.

```powershell
$out = "build/pss-tyler/lip-early"
New-Item -ItemType Directory -Force $out
$test = "$pss/instrumentation/fast-reset/lip-early.py"
& $python -B $test $movie
& $python -B $test $movie surface
& $python -B $test $movie sweep "$out/starts"
& $python -B $test $movie fine "$out/fine"
```

Use Ubuntu-24.04 with the existing [surface dump](../late-1042/search/README.md).

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/lip-early.cpp" -o build/pss-tyler/lip-early/check
cd build/pss-tyler/corner-study
../lip-early/check ../lip-early/starts ../lip-early/fine
```

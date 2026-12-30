# Can the floor 982 bypasses turn in time?

**Changing the wall sequence worked. The approaches still bring Mario to the upper road in deceleration.** On the fastest downhill candidate on floor 1513, the controller replay follows 1140 → 1000 → 1015 → 1199 → 1192 → 1042 → 1187. At sample 3693 Mario has +295.783844 speed, facing −9043. His Y is −2206.843262, already 298.34 units below the three reference airborne states. He is still on the ground with both first-person flags active.

## JP controller checks

[Saved inputs](beforepads.csv) cover all 41 selected score rows of the [calculator](beforepair982.cpp). The rows reuse 28 input histories, observed at 33 distinct history/sample pairs. The castle approach is prepared outside the level. From the ordinary window warp onward we use only controller input, starting with Kieran's opening. Each input triple lists buttons without A, stick X and stick Y. The two early-charge rows use the existing two-poll earlier release and start their listed inputs at 3583. The others begin at 3585. Subsequent polls use centered stick and no additional buttons.

All 41 inherited-A observations matched the calculator in X, Y, Z, speed, facing and floor. Of these, 29 were decelerating and 12 had just entered freefall. Both first-person flags were still set. With A released, 40 matched. The exception was the original-pair control `drop.range.orig`. At 3608 B plus C-up produces a jump kick at −382.934 with inherited A and a moving punch at −375.784 with A up. In the latter run Mario has stopped by 3703.

| Input history tested for further changes | Sample | Floor | Speed | Yaw | Last turn |
| --- | ---: | ---: | ---: | ---: | ---: |
| down.facing.alt88 | 3692 | 1513 | +291.435 | −9476 | 1188 |
| down.height.alt88 | 3693 | 1513 | +295.748 | −9070 | 1187 |
| floor.1512 | 3696 | 1512 | +292.660 | −7849 | 1188 |
| floor.1513 | 3693 | 1513 | +295.784 | −9043 | 1187 |
| height.alt94 | 3696 | 1541 | +292.684 | +4476 | 1194 |
| high.positive.alt94 | 3697 | 1583 | +291.884 | −5475 | 1186 |
| near.range.neither | 3697 | 1584 | +291.587 | +1481 | 1192 |

The seven rows match in both A histories. All seven are decelerating at the listed sample. The two 1187 lines differ earlier at walls 1000 and 1002. The line that skips both sets of turns travels through 1140 → 1002 → 1015 → 1199 → 1192.

## Changing inputs

We tried the 30 [short input changes](controller_transitions.py) at each sample in two windows on all seven lines. The first starts at 3601 and ends one poll after the final C-up. The second starts at 3660 and ends at the listed sample. After each short replacement we resume the original controls through six polls beyond the listed sample or earlier level exit.

| Per A history | Trials | Changed facing within five polls at absolute speed ≥291.264 | Fast visits near the target |
| --- | ---: | ---: | ---: |
| Earlier inputs | 5,820 | 3,086 | 129 |
| Later inputs | 7,530 | 0 | 2,250 |

A fast visit requires a trial to reach X [1050, 2350] and Z [−3600, −2300] from sample 3660 onward after the change at positive speed ≥291.264. Each column counts trials separately. Counts agree for both A histories. Among these visits, none had yaw in [−24240, −23209], none entered airborne or grounded butt slide, and none reached X [1588, 1593] and Z [−2696, −2694]. They would also need the correct Y, velocity, action and bounce state. These tests leave other input sequences and timings open.

## Replay

Run [beforepads.py](beforepads.py) from the workspace root with the existing JP project runtime and local fast44 movie. The script reads the saved inputs directly. The optional `--export` rebuilds the CSV from the calculator output and the original local input archive.

```powershell
$repo = 'reference-sm64-wmotr-abc-proof'
$src = "$repo/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$py = "$repo/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $py -B "$src/beforepads.py"
& $py -B "$src/beforepads.py" --vary
```

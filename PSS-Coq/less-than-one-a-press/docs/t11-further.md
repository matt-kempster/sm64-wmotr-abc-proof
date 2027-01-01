# A lower-speed finish from 1033

**+271.25 incoming works in the static calculation.** It is an upper bound on how much speed is necessary for this particular finish. We still need a way to reach 1033 with the right action, facing and speed from the PSS window.

This is the [same patch](t11-middle.md) used to work backward from the box. It assumes an incoming horizontal velocity along facing −13863, the first grounded butt-slide movement available and A inherited. The patch is centered on (680.3411865234375, −2348.819091796875, −5775.42578125), with X within 1/64 and Z within 1/32 of center. These conditions matter. Changing where Mario lands or how he's facing could change the speed he needs.

## Why it works

The [earlier +284 example](t11-reopen.md) bounced on 1585 during the 34th air movement. By steering sooner and changing the ground input, Mario can bounce one movement earlier, still high on the sloping road. His rebound starts at +37.5 vertical speed. Over 25 more movements his feet fall 262.5 units, so the viable rebound height is [−4161.5, −4107.5) for the low ground pound. The new examples both use that window.

| Event from the patch center, with archived camera projection | +275 incoming | +271.25 incoming |
| --- | ---: | ---: |
| Ground input relative to stored yaw | +7440 | +2640 |
| Projected raw stick on 1033 | (−100, −103) | (−127, −49) |
| Speed after grounded movement | +274.776093 | +272.240875 |
| Facing on departure | −13609 | −13819 |
| Rebound on movement 33, quarter 4 | 1410 | 1417 |
| Rebound Y | −4130.587 | −4128.602 |
| First freefall movement | 48 | 48 |
| X, Y, Z after air movement 58 | −6445.114, −4393.087, 5692.575 | −6462.892, −4391.102, 5689.168 |
| Speed before pressing Z | +260.629 | +261.340 |

The slower case is tight. Even its lowest projected Z is only 1.89 units inside [BBMaths’s pickup cuboid](box-star.md). The first rise after pressing Z brings Mario to Y −4371.102. The second reaches −4353.102 and overlaps the box. His feet reach −4281.102 by the early pickup check. The calculation checks headroom, overlap, the motionless ground-pound startup and the ordinary early object timing. It does not simulate the complete object list, cutscene or camera.

## What was checked

The [calculator](../instrumentation/fast-reset/t11_further.cpp) reuses the earlier ground, air and pickup code. Its movement regression matches the 56 archived air movements. For each new speed it checks **all 66,177 binary32 position pairs** at the specified Y twice. One pass uses the chosen relative angles. The second uses the nearest full-magnitude raw stick from the archived camera. Every position passes with one common schedule per speed in each mode. The projected schedules assume the recorded camera yaws, including camera +992 and stored slide yaw −14480 for the ground input. We have no guarantee the camera would follow this history.

The search varies the first slide, blocks of pre-bounce stick directions, steering through the first freefall movement and the later freefall input. That search is heuristic. Its sampled positions alone provide no exclusion or guarantee for a whole patch. The archived schedules below are checked separately by exhaustive position enumeration. We did not test intervening speeds exhaustively. No emulator, new prepared state or controller-access claim is involved.

## Reproduce

With the [existing static tables](rail-all.md#reproduce-the-result), run from the PSS proof directory in Ubuntu. The [saved output](../instrumentation/fast-reset/t11-further.txt) includes both projected raw stick sequences. Input 0 is on the ground. Input 58 is the last movement before Z.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -Ibuild/t11-static -I"$f" "$f/t11_further.cpp" -o build/t11-static/t11_further
(
    cd build/t11-static
    ./t11_further ../../instrumentation/fast-reset/t11-waiting.csv > ../t11-further.txt
)
diff -u "$f/t11-further.txt" build/t11-further.txt
```

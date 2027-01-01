# A lower-speed finish from 1033

**[Current results](t11-routes.md)** The latest calculated finishes work below +270. The comparisons here use earlier input schedules.

**[Later +2768 steering schedule](t11-turns.md)** A new program gets the entire patch down to +270.209228515625 without changing the target or the pickup clock.

**[Fixed-input follow-up](t11-lip.md)** Keeping the +2624 inputs below unchanged and checking each slower binary32 incoming speed gives +270.853271484375 at center and +270.853790283203125 over the full patch. The latter uses at most 274.246 units of early wall correction. These are thresholds for that one schedule in the calculator.

**+270.875 incoming works in the static calculation.** This is an upper bound on how much speed is necessary for this particular finish. We still need a way to reach 1033 with the right action, facing and speed from the PSS window.

This is the [same patch](t11-middle.md) used to work backward from the box. It assumes an incoming horizontal velocity along facing −13863, the first grounded butt-slide movement available and A inherited. The patch is centered on (680.3411865234375, −2348.819091796875, −5775.42578125), with X within 1/64 and Z within 1/32 of center. These conditions matter. Changing where Mario lands or how he's facing could change the speed he needs.

## Going outside the inner cuboid

The game uses a horizontal distance check. [BBMaths’s inner cuboid](box-star.md) is a convenient way to guarantee that test. A miss along one axis can still be close enough. These examples both use inherited A, a fourth-quarter departure and a rebound on air movement 33 quarter 4.

| At the patch center with archived camera projection | Inside the cuboid | Inside the full disk |
| --- | ---: | ---: |
| Incoming on 1033 | +271 | +270.875 |
| Full ground input relative to stored yaw, raw stick | +2592 (−126, −48) | +2624 (−122, −47) |
| Speed on departure | +271.997711 | +271.868317 |
| Facing on departure | −13829 | −13819 |
| Rebound floor | 1410 | 1417 |
| First freefall movement over 1585 | 48 | 48 |
| Position after movement 58, before Z | −6460.209, −4387.794, 5688.632 | −6465.937, −4387.511, 5686.839 |
| Speed before Z | +262.771 | +262.845 |
| Greatest horizontal distance across the patch, either input model | 110.838105 | 116.076607 |

In the slower case Z falls about 0.43 short of the cuboid, yet every point is within the required radius of 117. On pressing Z the first rise to Y −4367.511 already overlaps the intact box. The full 110-unit rise reaches −4277.511. Each schedule uses 33 pre-rebound inputs, then three distinct steering phases on movements 34–38, 39–44 and 45–48, then a common input on movements 49–58. The [output](../instrumentation/fast-reset/t11-further.txt) records the relative bins and raw stick sequences.

At +271 the summed horizontal lengths of the nominal pushes are at most 272.692, and at +270.875 at most 274.084. Each example has at most 16 contacts. All occur by the first rebound. Neither requires any correction after the rebound. A lower bound that assumes only 116 units of available wall movement would miss both.

Keeping the +271 airborne inputs but selecting +2560 on the ground works at the center in both modes. Only 35,910 of 66,177 positions pass the same checks. Changing to +2592 makes the full patch work.

## Why the earlier rebound helps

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

Both examples enter freefall over live floor 1585. For every checked position and both input modes, all wall pushes happen by the first rebound. The +275 case has at most two contacts. Their horizontal lengths sum to at most 33.151 units. The +271.25 case has at most six contacts and the sum is at most 115.612. These sums use the calculator's nominal binary32 correction vectors, including body checks and airborne quarters, before addition to position. No push follows either rebound.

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

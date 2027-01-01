# The slowest successful turn through +2767

**Update.** The [larger positive turns](t11-positive.md) now give a slower finish at +269.942230224609375. The exact result below still holds under its original turn limit.

**+269.956878662109375 is the exact incoming speed needed at some point on the 1033 patch, if the signed ground turn is at most +2767.** The static [takeoff calculation](../instrumentation/fast-reset/t11_bins.cpp) and the [successful pickup calculation](../instrumentation/fast-reset/t11_bend.cpp) meet at that value. The larger turn +2776 now beats that speed. Finding a controller route to this patch from the PSS window is still open.

The question concerns the [same 66,177 positions](t11-turns.md), incoming horizontal velocity along facing −13863, the first uncapped grounded butt-slide movement, A already held, no new A press and no more than 116 units of total horizontal wall correction through the rebound. No correction is allowed afterward. The pickup test uses BBMaths’s low ground-pound timing and the full horizontal disk of radius 117.

## Why this restricted result is exact

The ground turn is the intended direction relative to stored slide yaw −14480. Each table entry represents 16 consecutive yaw values. Bins 0 through 172 cover 0 to +2767, including all 16 values of the bin beginning at +2752. Bins 2048 through 4095 represent the negative directions −32768 through −1. A normalized stick magnitude anywhere from zero to one is allowed in the binary32 interval test.

The smaller speeds in this set fail **at takeoff**. The interval check keeps direction, magnitude, launch velocity and the four ground quarters together. The last successful bin reaches its first unresolved speed at +269.956878662109375. At that exact speed, a full ground input in the same bin reaches the edge and the actual quarter-step calculator completes the flight. A different airborne steering sequence cannot help below this threshold if the slide has to leave on this movement.

The negative directions have no exit through +271.25. For nonnegative bins 0 through 171, the earliest possible exit is +270.031402587890625. Only bin 172 can leave at the new restricted minimum.

The [calculated finishes](../instrumentation/fast-reset/t11-bend.txt) use different controls. Comparing the counts across these rows cannot establish whether increasing speed helps a fixed schedule.

| Incoming speed | Relative ground direction | First raw stick | Successful positions | Largest radius, rounded up | Early wall correction, rounded up |
| ---: | ---: | --- | ---: | ---: | ---: |
| +269.956878662109375 | +2758 | (−123, −49) | 448 | 116.921 | 59.990 |
| +269.9674072265625 | +2758 | (−123, −49) | 234 | 116.280 | 60.914 |
| +269.995574951171875 | +2812 | (−124, −50) | 66,177 | 115.202 | 61.886 |

The last row gives a sufficient speed for the **whole** patch, outside the restricted range of turns. The first row settles the question for **at least one** position under the turn limit. Its 448 successes are for that schedule alone.

## What Mario actually does in the calculator

At the corner with the lowest X and highest Z, the landing is (680.325562, −2348.81909, −5775.39453). The fourth quarter brings him to Z −5711.99951 with +270.932617 speed and facing −13819. He travels around the west side of pillar 1393, rebounds on 1417 during movement 33 quarter four, and switches to freefall over live floor 1585 on movement 48. After 58 air movements he is at (−6396.51660, −4390.62988, 5653.65869), speed +260.00827. Pressing Z passes the early box interaction, clearance and star timing tests.

A small controller distinction mattered here. We first optimized a rough airborne steering sequence, then minimized the weighted turning loss by choosing among the 16 yaw values inside each chosen direction bin. Two earlier turns were adjusted to change where Mario crosses the pillar. The requested angles before raw stick rounding miss at the threshold. The actual raw inputs projected using the archived camera yaws succeed. We froze both those raw inputs and the relative directions they deliver. Each frozen schedule is checked independently over the full patch, with no further input selection. A different incoming camera history can produce different steering.

A second calculation suggested a lower-speed approach east of the pillar. Its smooth path ignored an obstruction. At +262 with ground direction +6400, movement 27 quarter two runs into walls 763 and 769 near (−5033, −1747) in X and Z. This rejects that particular approach. It leaves other ways through the area open.

## What remains

Ground directions outside this exact result start at +2768 and extend through +32767. Some can leave more slowly. Their launch direction, wall contacts, live-floor clearance and final displacement must work together. Searching turns and freezing successes supplies upper bounds. The departure interval scan supplies a lower bound for its stated subset. These are external calculator results with the existing [Rocq movement lemmas](t11-lip.md). No emulator, prepared game state, controller history from the PSS window or new global Rocq theorem is involved.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) and run from the PSS project directory on Ubuntu.

```bash
f=instrumentation/fast-reset
for name in t11_bins t11_bend
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
csv=../../instrumentation/fast-reset/t11-waiting.csv
./t11_bins "$csv"
./t11_bend "$csv" > ../t11-bend.txt
diff -u --strip-trailing-cr ../../instrumentation/fast-reset/t11-bend.txt ../t11-bend.txt
./t11_bend "$csv" 262 6400
```

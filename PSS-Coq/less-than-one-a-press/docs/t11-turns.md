# How slowly can Mario arrive at the 1033 landing?

**[Current results](t11-routes.md)** The [turn of +2776 with new air inputs](t11-positive.md) now beats the old minimum through +2767. This page records an earlier air sequence using the same ground direction bin.

**Earlier follow-ups** give a [restricted minimum of +269.956878662109375](t11-bend.md), a full-patch solution at +269.995574951171875 and an [all-turn lower bound of +256.3089599609375](t11-road.md) with the 116-unit early wall allowance. The fixed program below retains its own thresholds.

**+270.209228515625 works everywhere on the [1033 patch](t11-further.md) in the static calculator.** This improves the previous whole-patch +2624 program by 0.644562 speed. The new program uses the +2768 ground bin and a different set of airborne turns. Its exact center threshold is +270.208404541015625. Other input sequences may work more slowly.

The open question is how to get to this patch through controller inputs from the PSS window. Assume the first uncapped grounded butt-slide update, inherited A with no new press, incoming horizontal velocity along facing −13863, stored slide yaw −14480 and the archived camera history for the raw inputs. Speeds refer to arrival **before** that ground movement. The patch has 66,177 binary32 positions, with X within 1/64 and Z within 1/32 of (680.3411865234375, −2348.819091796875, −5775.42578125).

## What the new steering sequence achieves

The [search](../instrumentation/fast-reset/t11_turns.cpp) varies the full-magnitude ground direction and airborne steering. It tests all 4,096 ground bins for a given airborne program during a search step. The airborne changes are heuristic. After finding the program `nextTurn()` at +270.25, we froze its relative directions and separately froze its raw sticks under the archived camera projection. The first stick (−128, −51) selects +2776, in the +2768 bin.

The ground interval check excludes every lower speed than +269.882415771484375 for takeoff in that bin at full magnitude. The [fixed checker](../instrumentation/fast-reset/t11_fixed271.cpp) covers every binary32 speed from +269.625 to +270.25 inclusive, 20,481 per input interpretation. It tests the center first, then corners, then all remaining positions at the earliest candidate for the whole patch. These checks establish the two fixed-program minima quoted above under both interpretations. They do not establish the lowest speed that works at **any one** point, since a speed rejected at center might still work elsewhere.

At the whole-patch threshold, Mario leaves the ground on quarter four, rebounds on 1417 on movement 33 quarter four, switches to freefall over 1585 on movement 48 and reaches the Z input after 58 movements. In the projected center run, the rebound is at (−6354.403, −4128.319, −780.497). The Z position is (−6397.210, −4390.819, 5654.044), with speed +260.091 and facing +839. All positions pass the [low ground-pound interaction and timing tests](box-star.md), including the full strict radius of 117. The largest calculated radius is 116.604 rounded up. Wall corrections total at most 64.451 before the rebound and zero afterward. One speed step slower, the corner at maximum X and minimum Z ends with projected Z 5623.797, short of the target.

At Y −4390.819 the first ground-pound rise ends at −4370.819, just shy of the attack height. The second rise reaches −4352.819 and overlaps the box. The full rise reaches −4280.819 during the assumed early pickup window. The [saved results](../instrumentation/fast-reset/t11-turns.txt) include the raw stick sequence, the speed scan and its first failing neighbors. The +270.5 schedule on 1410 in the file is a separate comparison.

## What can be ruled out across *all* ground turns?

The [interval calculator](../instrumentation/fast-reset/t11_trade.cpp) adds a check to the [RailLip necessary conditions](t11-lip.md). The original travel calculation needs a certain speed on **leaving** the ground. In the narrow envelope through +256 no qualifying departure gained speed, so that same figure also bounded the incoming speed below. We now use each interval of ground directions, magnitudes and incoming speeds for both its launch speed and its ability to clear the edge. A cell is rejected if the launch speed is insufficient everywhere or every position stays grounded. The remaining cells are subdivided. This charges the ground loss once.

| Allowed cumulative wall correction | Required launch speed, rounded down | First incoming speed the check leaves open |
| --- | ---: | ---: |
| Up to 275 through rebound, none later | 252.10635 | 252.663024902344 |
| Up to 116 through rebound, none later | 252.78521 | 253.260345458984 |
| Up to 116 across the flight | 247.09066 | 248.426681518555 |
| No correction | 253.28047 | 253.695190429688 |

All 4,096 direction bins and all binary32 magnitudes from zero to one are included. Below +246.806182861328125 the previous lip calculation already excludes takeoff. The new calculation covers the remaining lower speeds through +256 and uses the 235 timing triples from the live-support, 80-unit snap table. These bounds retain RailLip's ordinary fourth-quarter departure without ground wall contact, initial vertical velocity zero, high positive speed branch, one terminal-speed rebound on the shared plane, live-floor freefall clearance and early low pickup. The movement bounds have Rocq support. The numerical enumeration runs externally.

Think of a wall pushing Mario 20 units left and a later wall pushing him 20 units right. His net displacement from those two pushes is zero. We charge 40 units against the allowance because either push could have helped at the time. This is a limit on total horizontal displacement from wall corrections, measured in position units. It does not count the distance he moves under his own velocity.

The new program fits both early-only rows. The [calculator output](../instrumentation/fast-reset/t11-trade.txt) leaves about **16.95 speed** between the lower and upper bounds for the whole patch with up to 116 early correction and none later. With up to 275 early correction that gap is **17.55**. These are differences between bounds, so there need not be any successful slower input at all. The no-correction row cannot use this program as its upper bound. Other action histories, extra rebounds, other landing patches and later box interactions remain open. No prepared state or emulator was used.

## Reproduce

Use the [project's static tables](rail-all.md#reproduce-the-result) from the PSS proof directory on Ubuntu.

```bash
f=instrumentation/fast-reset
for name in t11_turns t11_trade
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
csv=../../instrumentation/fast-reset/t11-waiting.csv
./t11_trade "$csv" > ../t11-trade.txt
./t11_turns "$csv" > ../t11-turns.txt
./t11_turns "$csv" fixed >> ../t11-turns.txt
diff -u --strip-trailing-cr ../../instrumentation/fast-reset/t11-trade.txt ../t11-trade.txt
diff -u --strip-trailing-cr ../../instrumentation/fast-reset/t11-turns.txt ../t11-turns.txt
```

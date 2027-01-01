# The 1033 flight has to enter the tunnel from the west

**The incoming speed must be at least +259.89111328125 on the small 1033 patch.** Passing west of pillar 1393 needs at least **+263.16278076171875**. These are necessary conditions from the static calculator. The [positive-turn finish](t11-positive.md) gives a separate upper bound. No arrival from the PSS window has been established.

Use the [same patch and movement assumptions](t11-road.md). Mario enters with positive speed along facing −13863 and stored slide yaw −14480, spends his first uncapped slide movement, leaves on quarter four and rebounds once on 1410, 1417 or 1585. He must enter freefall over a live floor and reach BBMaths’s low ground-pound pickup. Sum horizontal wall push lengths through the rebound, including body probes, with a maximum of 116. Allow none afterward. No canceled quarter, action interruption, extra rebound, later pickup or alternative landing patch is included.

## What the turn counts mean

The [earlier test](t11-bend.md) already covers negative turns and turns through +2767 at the old cutoff. The remaining 1,875 bins each span 16 intended yaw values. The [ground calculator](../instrumentation/fast-reset/t11_gains.cpp) encloses all normalized stick magnitudes in [0,1], including partial input. A bin stays open if the check cannot exclude every incoming speed, magnitude and position. The interval calculation can leave unresolved boxes, so open counts are upper bounds on possible bins.

| Strict incoming cutoff | Required launch speed | Pillar side | Open bins | Excluded bins |
| ---: | ---: | --- | ---: | ---: |
| +269.956878662109375 | +256.19863, previous test | either | 1,450 | 425 |
| +269.956878662109375 | +260.11676 | either | 1,362 | 513 |
| +269.956878662109375 | +263.62792 | west | 1,111 | 764 |
| +269.942230224609375 | +260.11676 | either | 1,361 | 514 |
| +269.942230224609375 | +263.62792 | west | 1,110 | 765 |

The last two rows cover +2768 to +24543 and +2768 to +20527 respectively. The rows overlap. Different sticks can share a launch bin, fail the same collision or run out of steering at exactly the same place. Counting them as independent attempts would exaggerate the odds of success. A tighter bound helps spend the search on different trajectories. The position, heading, action and speed at the end of the preceding flight still have to agree with the final one.

The coarse bin count stops early at unresolved leaves. A separate [minimum scan](../instrumentation/fast-reset/t11_trade.cpp) continues subdivision down to individual binary32 speeds, directions and magnitudes for the first surviving value across all those bins. The earliest survivor for the common travel bound is bin 390, full stick. It would still have to pass the airborne checks.

## Why the last crossing matters

Think of the front and east side of the tunnel as an L. Mario can arrive east of it, but he cannot cut through the corner at this speed. He needs to return in front of the opening and cross farther west.

1. Applying the previous lower bound to the remaining positive turns leaves a takeoff envelope X [427.59,445.24], Y [−2398.25,−2394.03], Z [−5712.98,−5704.06], yaw [−13848,−13421]. The same first input determines takeoff and speed. A launch below +256.19863 is already excluded. The upper speed +271.75 bounds pre-impact movement by less than 70 per quarter even with +0.16 gained per update. Wall corrections and rounding are separate.
2. Take the last crossing from below Z −1824 to at least −1824, through quarter 128 or the rebound if earlier. The [Rocq road inequalities](../proofs/RailRoad.v) put the body query after 32 movements at X ≤ −5845 with Z sufficiently high even after subtracting the entire correction allowance. In detail, substituting Y ≤ −2394.03 gives a projected Z ≥ −1589 before allowing one unit for conversion and 118 for corrections and rounding. An earlier rebound is already on the road. The [front check](../instrumentation/fast-reset/t11_tunnel.cpp) rules out X in [−5845,−5026] at that crossing. It uses the previous quarter's Z and absolute time and travel bounds, so prior crossings do not matter.
3. Assume the last crossing was east of −5026. A later pair of air-quarter endpoints j and j+1 would have to pass from X > −5026 to X ≤ −5026 with both Z ≥ −1824. The approach forces j ≥ 92. There are at least 11 quarters left to reach the body-corrected X ≤ −5845 since 10 × 70 + 118 is only 818, giving j ≤ 117. The 118 is a single shared budget of 116 plus two for rounding.
4. [The corner test](../instrumentation/fast-reset/t11_elbow.cpp) checks every possible wall list for both air probe pairs and any body probe between. Only 756, 763 and 769 can touch. They can only increase X or decrease Z. An air contact gives X ≥ −4976 or Z ≤ −1828. In its absence the two air probes see the same coordinates. At least one probe covers each required front or side rectangle, including diagonal seams. Consequently the later endpoint must have X < −5076 and Z > −1728. If the earlier Z is at least −1778, it needs X ≥ −4976, over 100 units away in X. Otherwise both axes need over 50 each, a distance exceeding 70.71. The wall pushes cannot help either crossing.
5. Thus the last crossing needs X < −5845. For X ≥ −5916 the most positive wall Z component limits the crossing to Z ≤ −1749. The inner side of the opening also forces X ≤ −5895 when Z > −1773 in this range. The calculator keeps the remaining possibilities together, including a looser bound Z ≤ −1636 farther west.

## From travel to incoming speed

The [weighted travel calculation](../instrumentation/fast-reset/t11_corners.cpp) keeps 102 possible combinations of rebound quarter, movements remaining and steering duration. For both pillar sides it checks the first crossing of Z −3300 and the last crossing of Z −1824 in order. It carries a separate cost for each crossing stage and unwrapped 16-yaw bin. If a movement includes the crossing, the projected distance is bounded by the more generous of the two endpoint coefficients. Early wall motion receives its full 116 allowance at the most favorable coefficient before or at rebound. The travel test allows two further units for rounding. This follows the [road projection method](t11-road.md) with a tighter initial yaw, the whole pickup disk enlarged to radius 117.001, and a joint forward and lateral stick allowance during freefall.

The height check compares 103,544,970 live triangle and integer-column combinations with the projected road. The greatest rebound excess is below 0.001 and the greatest trigger deficit is below 2905/4825 + 0.01. Allowing another 104 vertical additions at 2⁻¹² each keeps the extra error below 0.1 instead of the former two units. The trigger test still grants two columns of truncation.

Both sides have their weakest requirement at quarter 133, with 25 movements after the rebound and 16 of them before freefall. Rounding the [calculated results](../instrumentation/fast-reset/t11-corners.txt) down gives the launch requirements in the table. This calculation reuses the existing Rocq road and movement results. The new numerical checks are external to Rocq. The easiest surviving timing is a relaxation and may fail in the actual geometry. No emulator or prepared game state was used.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) and run in Ubuntu from the PSS project directory.

```bash
f=instrumentation/fast-reset
for name in t11_elbow t11_corners t11_gains
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
csv=../../instrumentation/fast-reset/t11-waiting.csv
./t11_elbow > ../t11-corners.txt
./t11_corners "$csv" >> ../t11-corners.txt
./t11_gains "$csv" 256.19863 260.11676 263.62792 @269.942230224609375 260.11676 263.62792 >> ../t11-corners.txt
diff -u --strip-trailing-cr ../../instrumentation/fast-reset/t11-corners.txt ../t11-corners.txt
```

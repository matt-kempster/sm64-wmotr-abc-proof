# Where could Mario spend the first bounce before 1541?

**The box depends on the clock.** For the landing that continues toward the box in the calculator, a rebound on floor 1601 on the second air update can come from X 4502–4701, Y −416.511 to −398.849, Z 5913–6118 if 31 full movements follow and the landing comes on quarter two of the next one. Only 20,487 integer X/Z cells in that box even have the right surface and height. Another timing gives another region.

The [full list](spent1541.csv) gives the outer box for each surviving floor and timing. An actual rebound must land on a matching surface within the box. A point inside the box can still have the wrong height, heading, speed, earlier approach or timer. These are calculator results using the static mesh. They do not prove controller access.

## Two different landings

All three tests end with the bounce already used, no transfer to freefall and zero sideways speed. They assume inherited A without a new press.

| CSV target | Landing on 1541 | Speed and yaw | What we know about the continuation |
|---|---|---|---|
| band | X 1489–1512, Z −2788 to −2765 | +288.390625 to +292, yaw −23632 to −23201 | Deliberately includes both targets and many unsuccessful combinations |
| exact | X 1505.00048828125, Z −2785.99951171875 | +290.949981689453125, yaw −23584 | [JP local test](direct_tail_jp.md) grounds and relaunches from this landing when supplied a spent bounce |
| aimed | X 1494, Z −2786 | +291.265625, yaw −23216 | The [aligned calculation](pin_feed_actions.md) continues to geometric box overlap |

The exact target fixes the landing coordinates and horizontal velocity. It leaves the time and pre-landing flight free. It does **not** require reproducing the separately supplied position before movement 31.

## Timing and floor check

[The reverse calculation](spent1541.cpp) follows the [earlier landing test](pin_feed_inverse.md). It allows any of the 19 rebound lifts, from +2 on update one to the +37.5 cap on update 19 or later. It tests all four final quarters. The first movement after the rebound uses that lift, then gravity subtracts four per movement down to −75. All cases first have to pass the last-quarter road test. The road drops by at least 4.290 over the last quarter. A vertical speed of −16 or gentler couldn't cross it from above.

| Target | Timing cases represented | Timings with a possible triangle | Timings after checking integer cells | Floor and timing boxes | Floors | Latest landing |
|---|---:|---:|---:|---:|---:|---|
| band | 11,912 | 152 | 152 | 336 | 30 | 34 q3 |
| exact | 11,912 | 88 | 83 | 209 | 24 | 34 q2 |
| aimed | 11,912 | 62 | 58 | 147 | 13 | 34 q2 |

The clock starts on the first airborne movement of a fresh zero-lift departure. For rebound update i, n complete movements after the rebound and final quarter q, the landing comes on movement i + n + 1, after 4(i + n) + q nominal quarters including the rest of the rebound movement. The rebound ends movement on contact. Earlier contact in that movement does not buy extra quarters on the next one.

| Target | Outer X | Outer Y | Outer Z |
|---|---:|---:|---:|
| band | 1943–5535 | −1860 to −262 | −1951 to 6741 |
| exact | 2060–5440 | −1018 to −283 | 31–6741 |
| aimed | 2233–5440 | −906 to −283 | 4672–6741 |

The 13 possible aimed surfaces are 1548, 1549, 1550, 1552, 1597, 1599, 1601, 1602, 1606, 1612, 1614, 1615 and 1619. The other two targets have different lists in the CSV. No target retained floor 1591.

The calculator grants up to 513 units of turn per update, speed change between −2.86 and +0.16, every wall predecessor from the [interval wall queries](pin_turn_geometry.cpp), and a one-unit margin for the rebound support. At each body check where the timer would force freefall it requires a possible nearby floor. It keeps all matching floor candidates without requiring the right selection order. For the first bounce it also requires normal Y at least 0.9848077. A final pass clips each floor to integer X/Z queries that actually pass the triangle test and have binary32 height within the interval. Bounds include the whole relevant truncation cells. Counts of integer cells can repeat between timing rows. The 66–165 completed movement cases share a terminal suffix, and the calculation checks that the suffix alone fails. See [the timing argument](pin_feed_inverse.md) for the cutoff.

## Testing paths inside the cuboids

[The forward check](spent1541check.cpp) inverts the velocity with two ideal full-strength stick directions, then simulates the flight including collision checks. The first relative direction runs from 0 to 32768 in steps of 512, the second in steps of 256. The switch follows any number of full movements. Reversing without wall pushes proposes starts only. We then require the static simulation to stay in air slide, land on 1541 and match both horizontal coordinates, speed and yaw exactly. We also try the same aligned continuation for each landing.

| Target | Direction and timing trials | Distinct matching starts | With geometric box overlap | Pass earlier drop | With nearby support | With compatible direction |
|---|---:|---:|---:|---:|---:|---:|
| exact | 6,263,595 | 938 | 0 | 795 | 189 | 0 |
| aimed | 5,349,630 | 243 | 243 | 190 | 18 | 0 |

The 938 matches came from floors 1599, 1601, 1602, 1606, 1612 and 1614. The 243 came from 1601, 1602 and 1606. Each row uses a single continuation after contact. A missed box on that continuation leaves other sticks open.

* One exact match starts on 1601 after a first-update rebound at (4866.55566, −346.658569, 5755.77686), +296.87265 and yaw −31544. Use +2048 relative to facing for 18 movements, then +10752. The proposal uses 31 full movements and lands on the third quarter of the next one.
* One aimed match starts on 1601 after a second-update rebound at (4573.7959, −403.501831, 5935.43066), +305.363312 and yaw +32573. Use +4096 for 21 movements, then +16384. The proposal uses 31 full movements and lands on the second quarter of the next one.

[The earlier entry check](spent1541entry.cpp) reuses [the ordinary launch test](fresh14.md) on each of those starts. It widens the incoming heading range by one more unit for every air update. Where a nearby support exists it still needs a launch toward increasing Z. Air velocity points the other way even allowing a 45° difference between ground travel and facing at release. This last check assumes a zero-lift launch, at most 130 intended units per horizontal axis on the last ground quarter, support height within one unit and no intervening change to the movement action. It covers the supplied matches only. A different stored velocity, extra action, canceled quarter, vertical correction or another landing can change the result. None of these static simulations runs object interactions. A [separate JP replay](spent1541_jp.md) starts at the second 1601 example, lands slightly off the ideal center and collects the box star.

## Reproduce

In Ubuntu-24.04 from the PSS proof directory, with the existing surface export, run

```bash
p=$PWD/build
for job in spent1541 spent1541check spent1541entry; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include "instrumentation/fast-reset/$job.cpp" -o "$p/$job"
done
cd ../../../build/pss-tyler/corner-study
for target in band exact aimed; do
  "$p/spent1541" "$target" > "$p/spent1541-$target.log"
done
"$p/spent1541check" "$p/spent1541-exact.log" "$p/spent1541-aimed.log" > "$p/spent1541check.log"
"$p/spent1541entry" "$p/spent1541check.log"
"$p/spent1541entry" "$p/spent1541check.log" --list-aimed > "$p/spent1541-1606.csv"
```

The CSV uses the `age` rows from each log in the same order. Intervals are printed to nine significant digits so each bound round-trips as binary32. The two entry summaries use target 0 for exact and 1 for aimed.

The optional `--list-aimed` command exports [all 18 aimed rebounds with possible earlier support](spent1541-1606.csv). The drop and support masks use bits 1, 2, 4 and 8 for rebound quarters 1 through 4. A mask of 3 allows either quarter 1 or 2. The Y coordinate uses the same integer X/Z floor query as the forward calculation. The last column measures how much separation between facing and ground velocity would first admit positive Z motion. It uses the cosine table in both directions and subtracts 513 yaw units per airborne update, with a lower bound of zero. Here the nearest positive bin ends at yaw +16383. For example, row 10 gives 28952 − 16383 − 3 × 513 = 11030. Satisfying the sign alone does not establish enough displacement to leave the edge.

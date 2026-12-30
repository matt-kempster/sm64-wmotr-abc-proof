# Steering into the recorded rebound on 1585

**The reference launch has just 76 yaw units of room in this speed test.** Mario leaves the last grounded slide at +291.579803 facing −23408. The target is the first bounce on 1585 at +259.492950439453125 facing −4384. The shortest turn is 19,024 units. In 40 ordinary airborne butt-slide movements at that initial speed, even an optimistic turn can cover at most 19,100. In 39 it covers at most 18,729. These are [calculator bounds](aimturn.csv), separate from the geometry and any controller approach.

## How speed limits turning

In the game's `update_air_with_turn` a forward stick adds speed. A sideways stick adds yaw. Mario can do both at once, but only to the extent allowed by the same stick. Above the speed threshold each ordinary movement costs 1.35 before the forward term. There is one update even when the last contact happens on quarter one. At a given angle, full magnitude maximizes both the absolute forward contribution and the absolute yaw contribution. We allow all 4,096 direction bins regardless of camera, and either sign of the contribution.

[The filter](aimturn.h) uses the real direction tables. For each integer yaw change k up to 512, take the largest absolute forward contribution among bins permitting a change of at least k. A motion by a fractional angle can change the stored integer heading by its ceiling. For example, adding 490.3 to a negative heading may advance it by 491. We use that larger value. The sum is bounded by the two adjacent integer headings before rounding. Those endpoints are exactly representable, so neither the float add nor truncation can push the stored yaw past them. This covers crossing zero and signed wrap. A shorter stick cannot exceed these bounds.

For each n and shortest absolute difference d, the table maximizes the sum of the forward allowances for k and the best remaining allowance for d−k in n−1 steps. A detour or a wrap only costs more total angular change. We take absolute values throughout, rounding each forward contribution up to a multiple of 2⁻²². To see if an initial speed might work, center the interval on 259.492950439453125 + 1.35n. Add and subtract the computed allowance plus 0.000062 per movement. The two rounded speed operations each cost at most 2⁻¹⁵ for positive high speeds below 1024. The representation error of 0.35 fits the remaining slack. Subtraction of 1 is exact in this regime. This assumes ordinary arithmetic, no wind, no change of action, unchanged speed and facing through wall corrections, and no other writes. The target and 180-update horizon keep all possible high speeds inside this range.

| Air movements | Speed interval left at yaw −23408 | Max turn at the recorded +291.579803 |
| ---: | --- | ---: |
| 37 | Too few turns | 17,969 |
| 38 | +298.369305 to +323.216596 | 18,353 |
| 39 | +294.061339 to +330.224562 | 18,729 |
| 40 | +291.006698 to +335.979203 | 19,100 |
| 41 | +288.631078 to +341.054823 | 19,470 |

Extra speed eventually hurts. At 40 updates, +310 permits the full 20,480 yaw units in this relaxation, +330 permits 19,727 and +350 only 16,291. Accelerating to +350 creates a second problem. Mario has to shed enough speed to match the destination while turning. A negative entry in a turn-limit column means that even flying straight cannot deliver the requested speed. The [duration table](aimturn.csv) includes 19 through 180, covering the ordinary zero-lift start and the +37.5 rebound, with extra times left in deliberately. It applies no height or timer test.

## Intermediate positions and headings

[The two-sided calculation](aimturn-path.csv) fixes the recorded release speed, heading, target and time, allowing new steering on every movement. At each possible intermediate yaw it intersects the speed interval from the start with the interval needed to finish. Movement 20 allows only −14212 through −13580 and +273.184562 through +277.888192. These are enclosing ranges. A particular yaw can have a tighter speed limit. All 820 nonempty subpaths and every intermediate state in the [recorded pickup from a supplied start](spent1541_jp.md) pass the checks. The velocity columns are the intended movement components before wall corrections. Row 0 gives the arithmetic projection of the release speed and yaw as a reference.

The [inverse geometry check](aimturn-inverse.cpp) uses those velocity ranges without fixing the X and Z of the release. It works backward from X −6819, Y −4155.064453125, Z −497.40478515625 on all four possible contact quarters. It undoes the air, body and ground wall checks, uses ordinary zero initial vertical velocity, and requires nearby support after air movement 30. Before the final grounded quarter we grant an arbitrary ground heading and 74 units per axis including rounding. The last grounded support must agree with the ordinary selected floor at that point. This test does not model remote slides.

Only **1220, 1541, 1583 and 1584** survive as possible last supports in that calculation. The [ten floor and quarter rows](aimturn-inverse.csv) enclose 63,328 candidate queries counted separately by contact quarter and triangle. [Integer strips](aimturn-strips.csv) preserve the holes. Floor 1220 survives only in Z −2811 through −2320, separated from the eight [previous boxes](into1220.md) by at least 407 units. These conclusions apply only to this release speed, facing, timing and motion model. A slide on a neighboring face could reach the last support through earlier ground quarters.

The last quarter uses the actual floor normal Y. We enclose a circle of radius at most 72.895 with 128 squares of half-width 1.81 centered on table directions. Half the arc spans at most 1.790 units, leaving room for table and float rounding. Each box goes through both wall checks. We keep it if a floor query in the result can drop more than 100. This grants directions that Mario might be unable to use while facing −23408.

The column `reference_vector` instead uses (−227.919678, −181.855438) with 0.002 units of slack per axis on the ground quarter. It leaves 20,026 queries. All 98 of the ones on 1584 are removed by the additional preceding-wall and support tests described in the [launch report](../../docs/aim-launch.md). For either column these are necessary conditions. Some rectangles combine extremes that cannot occur together.

## Reproduce

In the PSS project directory in Ubuntu-24.04, with the recorded flight and static geometry available, run

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
for f in aimturn aimturn-inverse; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "$src/$f.cpp" -o "build/$f"
done
build/aimturn ../../../build/pss-tyler/direct1597-rom/aim.csv build/aimturn-path.csv >build/aimturn.csv
(cd ../../../build/pss-tyler/corner-study && "$p/build/aimturn-inverse" "$p/build/aimturn-strips.csv") >build/aimturn-inverse.csv
for f in aimturn aimturn-path aimturn-inverse aimturn-strips; do
  cmp "build/$f.csv" "$src/$f.csv"
done
```

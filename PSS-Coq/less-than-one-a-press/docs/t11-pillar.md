# Which side of the pillar can Mario take?

Mario has to go around the pillar before he can rebound. On the **first airborne quarter** that ends at Z −3300 or farther downhill, the [static calculator](../instrumentation/fast-reset/t11_pillar.cpp) rules out this strip of X positions.

| Quarter since leaving 1033 | X excluded, endpoints included |
| --- | --- |
| 1–83 | −4895 to −4594 |
| 84–156 | −4895 to −4588 |

That first crossing has Z at most −3112. When its X is between −5000 and −4300, its Z is at most **−3229**. For instance, a steering calculation that puts Mario at X −4800 and Z −3275 on this first crossing has missed a collision. It cannot count the crossing as ordinary airborne progress.

This is a necessary condition in the [ordinary flight model](t11-lip.md), before the one rebound on 1410, 1417 or 1585. Use launch X ≥ 420, Z ≤ −5695, Y between −2406 and −2385, vertical velocity zero and positive launch speed at most +271.75. The [ground envelope](../instrumentation/fast-reset/t11_lip.cpp) allows up to 1.5 extra launch speed, so this covers incoming speeds through +270.25. Allow at most +0.16 speed gain per air update and **116 units** of total horizontal wall correction through the rebound. Sum the lengths of all pushes, including the body checks. These conditions allow every airborne steering choice. They leave both sides of the pillar open.

## Why the split holds

1. The ground departure is behind Z −3300 and every proposed rebound is beyond it. [RailLip](../proofs/RailLip.v) bounds the rebound quarter by 156 under its timing hypotheses. Until then each quarter advances less than 71 horizontal units on its own. Even spending all 116 units of correction on this quarter leaves Z below −3112. Through quarter 78 even the near corner of the excluded strip lies beyond Mario's travel budget.
2. Consider a first crossing at X in [−5000, −4300]. The quarter starts before Z −3300. If the two body probes alone could push Mario across, both probes would be in X [−5188, −4112] and Z [−3417, −3112], counting back from the end of the body checks. None of the possible walls there pushes toward positive Z. The same argument applies to the two air probes, now counting back from the end of the quarter. Only the quarter's own motion could have carried Mario across. Its final Z is therefore at most −3229. Both air probes must test locations with Z in [−3300, −3229].
3. A probe west of the strip cannot be pushed east into it. East of X −4658 every possible push keeps X fixed or moves it east. Consequently, for an excluded endpoint both air probes must have started within the strip. For quarters 79–83 the lower probe must contact triangle 1374. That face pushes Z back to −3301 or lower. Starting on quarter 84 the upper probe can also reach the pillar. Either 1374 catches that probe or the lower probe must contact 1388. The two probes are separated by 120 in height and their positions near the common diagonal can only move east. This avoids assuming perfect numerical agreement of two rounded triangle tests along the diagonal.

The calculator uses closed binary32 intervals with the same operation order as the ordinary wall probes. It checks every applicable static wall list and uses the original query point for every wall on that list. The grid has at most 22 walls per list. Each vector addition under 16384 in absolute coordinate size costs less than 0.0007 units in Euclidean error. Allow this even on every possible contact and include the air movement itself. This leaves less than half a unit of error per quarter. An axial front-wall correction uses a normal of exactly (0, 0, −1). If earlier walls have already decreased Z, monotonicity of rounding keeps that final coordinate at or below −3301.

## Reproduce

From the PSS proof directory with the [static tables](rail-all.md#reproduce-the-result) in place, run

```bash
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -Iinstrumentation/fast-reset instrumentation/fast-reset/t11_pillar.cpp -o build/t11-static/t11_pillar
cd build/t11-static
./t11_pillar
```

This is a calculator result with Rocq-supported timing hypotheses. It provides neither a controller history nor the actual minimum over all inputs.

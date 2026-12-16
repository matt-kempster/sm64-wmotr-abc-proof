# Nearby charge search at speed 310

**No new repeatable charge above 309 emerged in this search.** The closer rail tops failed a same-height landing test even allowing multiple walls. A separate search at ground speed 310 found close returns only at the two known lower rails, 982 and 1131. [Local braking](brake-local.md) can amplify ±305 to ±312.807, and two other supplied 1507 starts lead to the box star with inherited A. The [controller approach, drop and action tests](approach.md) narrow what could reach those starts.

nim identified T11. Kieran developed the reference recordings. The [1023 replay](../rail-1023/README.md) and its Rocq result cover a controller approach and a single-wall geometry test. The independent calculations below are outside that formal result.

## Returning to the top of a rail

Consider a short backward charge cycle of the kind seen on 982. Mario slides off an edge, then a wall pushes him back horizontally and he lands at essentially the old height. Is a similar reset possible on the rails by T11 when **several walls** act together?

[The rational calculation](rail.py) reads the PSS collision vertices from the local decomp checkout. It considers the following top faces.

- The inside set contains 1016, 1020, 1021, 1024, 1025, 1028, 1029, 1032, 1033, 1023, 1036, 1039 and 1040.
- The outside set contains 1171 through 1178.

The last nonempty air collision query is assumed to have radius 50 at Y + 30 or Y + 150. It can use several distinct static triangles at the **same query point**. An earlier push may help Mario reach that point. The output must be tested against the landing floor without further horizontal movement. The height under test is the plane height of the proposed landing floor at the corrected point. The vertical test includes four units of slack for truncation, rounding and a small height change. The ground-pound recovery onto 1023 begins much higher and does not fit these assumptions.

The program derives a bound on the number of simultaneous pushes. For walls in the relevant height range, at most ten vertical wall regions share a horizontal point inside the level bounds. Allowing wall 883 as well gives eleven. Expanding the 21-floor box by that much potential displacement excludes 883 by plane separation. At most six vertical wall regions share an input inside the expanded box.

| Simultaneous wall triangles | Floor and wall sets sharing an input region | After testing the output against the floor | After testing both possible query heights |
| ---: | ---: | ---: | ---: |
| 1 | 346 | 0 | 0 |
| 2 | 761 | 32 | 0 |
| 3 | 606 | 0 | 0 |
| 4 | 189 | 6 | 0 |
| 5 | 24 | 0 | 0 |
| 6 | 3 | 0 | 0 |

Thus 38 of 1,929 combinations survived the horizontal test. All 38 failed the vertical test. For example, horizontal overlap alone is possible on 1023 with two walls, but the projected wall triangles do not contain a query at the required height. Positive controls admit 982 with 768 and 1131 with 767 at both query heights.

### Calculation details

For a vertical wall with horizontal raw normal `n`, vertex `p`, and squared normal length `s`, the radius-50 correction at `u` is

```
n * (50 / sqrt(s) - dot(n, u - p) / s)
```

The program uses the sum of corrections at one input point, matching the structure of the [wall query](../../../../../reference-sm64-decomp/src/engine/surface_collision.c). It clips a polygon by affine inequalities, retaining boundaries. The first filter allows up to 50.05 distance from the plane and 0.05 extra horizontal projection. Each such shift is at most 100.05 units. A box padded by 608 covers six shifts and the chosen floor tolerance. Nonvertical faces in the height range are checked separately for plane separation. Each floor edge test is widened for 1.1 units per horizontal axis. The projected wall triangle inequalities allow 0.05 horizontally and four vertically.

Clipping uses exact rational arithmetic. In the correction, the length is rounded down in millionths by integer square root. For a nonzero integer normal, the resulting error in each ideal displacement component is at most 0.00005 per wall. The floor and projection tolerances are wider than this rounding. This is a check of the stated geometric conditions. It does not derive all binary32 errors or collision-list behavior from game execution. It leaves open height-changing cycles, a return without a push in the landing quarter, longer cycles, dynamic surfaces, other floors and other actions.

## Sampling beyond the original straight-line screen

[The edge search](edge.cpp) includes shared seams, oblique headings and multiple wall pushes. The reported numbers count geometric trials, including repeated coordinates, not controller inputs. It reuses the [static movement filter](../late-1042/search/README.md). It follows the first quarter on the ground, requires a drop of more than 100 units, then checks the first air quarter at the old height. A close return lands within three horizontal units of the starting point.

| Trial | Ground samples | Drops | Candidate air landings | Close returns |
| --- | ---: | ---: | ---: | ---: |
| Backward at 310 | 222,871,778 | 34,671,044 | 2,557 | 436 |
| Shallow slopes, forward at 310 | 313,482,061 | 101,103,907 | 1,496,586 | 0 |
| Backward control at 190, unshared edges only | 49,398,946 | 18,714,592 | 1,272 | 806 |

Of the 436 close returns at 310, 152 start on 982 and 284 on 1131. At 190 the filter also finds 981 and 1541. It misses known examples on 1220, which illustrates why a missing candidate cannot exclude an entire charge mechanism.

Travel headings are sampled every 256 game angle units, with steps of 16 near cardinal directions. The air check tries fifteen nearby headings at each drop. The backward search requires a downhill projection of at least 0.065 and a nearby opposing wall. The forward search tests projections from −0.035 to +0.06. Forward air control can gain up to about 0.15 per update where backward movement loses about 0.85 in a straight-line approximation. The model gives these favorable speeds to all fifteen alternatives. Some combinations may be unavailable to the controller. Other speeds, steering, points between samples, nonlocal wall sequences and longer steps could give different results.

## What the game does with −310 already supplied

[The JP replay](land.py) starts from each of the seven [known landing setups](../entry/probe.py) that previously charged from low speed. It supplies −310 signed speed, zero lateral velocity, the corresponding heading and floor, then checks all 65,536 raw stick pairs with no buttons for the next update. The seven setups are independent. The game determines the motion after setup.

| Starting floor | First-update freefalls | Of those, close edge departures | Example result on the second update |
| --- | ---: | ---: | --- |
| 1220 and 1541 at each of the two upper edges | 0 of 262,144 | 0 | Stomach slide, magnitude 100.99–101.25 |
| 981 | 65,536 | 0 | Still falling at −310.241 |
| 1131 | 33,441 | 9,256 | Back on 1131 at −310.529 |
| 982 | 32,805 | 8,579 | Back on 982 at −310.271 |

A close edge departure requires a front push, unchanged Y, X within one unit and Z within 0.03 of the original position. In the 981 example wall 770 pushes Mario to X = −5895, so freefall does not mean the charge can repeat. On the upper edges all trials give a stomach slide. The one-update sweep and the two-update examples cover 458,752 first sticks and seven continuations. They leave other landing angles, speeds, coordinates and buttons open.

## What if the drop or landing occurs later in the update?

[The multi-quarter screen](quarters.cpp) permits the drop on any of four ground quarters and the landing on any of four air quarters. It uses the same 21 rail tops above, plus separate controls on 982 and 1131. A return within three XZ units could be worth testing as a repeating charge. None of the nearby rail trials returned that closely.

| Ground travel speed and air change | Rail faces with starts | Sampled starts | Ground drops | Air landing candidates | Returns under 3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 310, −0.85 | 17 | 12,265,888 | 10,653,442 | 0 | 0 |
| 335, −0.85 | 17 | 12,265,888 | 10,801,713 | 0 | 0 |
| 310, +0.15 | 21 | 44,352,512 | 34,551,040 | 715,733 | 0 |

The two backward screens require a downhill normal projection of at least 0.065. This omits 1175–1178. The positive-speed comparison admits every sampled direction. Its closest landing moved **152.249573** units from 1032 onto 1023. Even the 167,762 candidates landing on the same triangle did not give a short return. The controls at 310 and −0.85 found 52 close returns on 982 and 179 on 1131. At 335 those counts were 36 and 160.

This is a static search with supplied travel speed. Sample the integer neighborhood within one X and Z unit of each triangle edge raster point, with optional 0.98 offsets away from zero on each axis. Recheck the floor after initial wall correction. Use a travel yaw every 256 angle units. Each drop tries 15 air deviations from −896 to +896 by 128, at constant Y, allowing 0.001 for landing. This can continue through contacts where real actions would stop. The counts include repeated coordinates and multiple air choices. The search leaves room for a moving charge along the rail, other height changes, speeds, headings and actions. It does not establish a speed maximum.

With the same local surface table and directories as below, build and run in Ubuntu-24.04.

```sh
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/quarters.cpp" -o "$work/quarters"
(cd "$work" && ./quarters 310 256 0 && ./quarters 335 256 0 && ./quarters 310 256 1)
```

Rows give floor, starts, four drop counts, four landing counts, same-floor count and close count. When a landing exists the remaining fields give closest distance, both quarter numbers and the initial and final records (X, pre-landing Y, Z, travel speed, yaw, floor).

## Reproduction

Use the [guide](../../docs/guide.md) for the Wafel Python runtime and movie. Run `rail.py` with standard Python. Run `land.py` in Wafel Python with the local movie as positional argument. The optional `--samples-only` checks the seven shorter continuations. For the C++ screen use `dump.py` from the [1042 search](../late-1042/search/README.md) to prepare the local surface table. From the workspace root in Ubuntu-24.04, run

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/near-charge
work=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -march=native -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/edge.cpp" -o "$work/near_edge"
cd "$work"
./near_edge 310 256 3
./near_edge 310 256 7
./near_edge 190 256 2
```

# Can Mario reach the +309.850 rebound on 1597?

**Air update three is too early.** The road behind Mario is too low for an ordinary launch. On the immediately preceding quarter Mario would already pass over 1597. If he came from the lower road, that quarter would land him early. Launching farther back can solve the height problem, but the calculator finds no ordinary facing-aligned release that makes the drop and reaches this rebound.

The [calculator](incoming1597.cpp) works backward from X 5172.88232, Z 5292.66064, Y −256.815063, speed +309.850006 and yaw +30208. It allows all four possible quarters of first contact. The launch Y includes the 100-unit drop test. The last column gives the highest triangle anywhere in a deliberately enlarged area around the required ground step.

| Contact quarter on update 3 | Required launch Y | Highest support Y | Floor |
|---|---:|---:|---:|
| 1 | −251.236 to −250.787 | −323.716 | 1599 |
| 2 | −259.874 to −248.785 | −319.815 | 1599 |
| 3 | −260.393 to −246.783 | −324.541 | 1599 |
| 4 | −258.395 to −244.781 | −328.626 | 1603 |

The [earlier calculation](fresh14.md) found possible supports on the first two quarters by allowing a deep snap onto 1597. Checking every intermediate quarter removes those possibilities. Even if the final landing could snap upward by 79 units, Mario has to clear the selected floor one quarter earlier at integer X 5153 or 5154 and Z 5367.

## How much freedom did we give Mario?

* The arrival may vary by 20 units in each of X and Z, 10 speed and 320 yaw units independently. The Y coordinate follows the 1597 triangle.
* The ordinary flight starts at zero vertical velocity. Gravity subtracts four per movement down to −75. Each earlier speed lies between 0.16 less and 2.86 more than the next. Turning up to 512 yaw units per movement is allowed independently. The search uses the game's trigonometric bins and adds 0.002 units per axis to each inverse quarter.
* The calculation reverses both air wall checks, the body checks between movements and both final ground wall checks in their respective orders. It keeps the unpushed position and possible wall predecessors. Airborne quarters need a selected floor strictly below Mario and ceiling clearance. Large boxes skip the clearance filter, keeping extra possibilities.
* On update three the last ground quarter may travel up to 130 units per axis **in any direction** before wall corrections. The prior support may differ by one unit in height. This includes a much larger region than a normal quarter at this speed.

Across the widened cases the prior airborne floor check falls in X 5130–5177 and Z 5343–5391 at Y above −339. Ground support queries fit inside X 4700–5210 and Z 5770–6400. The four required launch intervals all start above −268, while all four individual support maxima are below −299. The shared rectangle is larger than any individual search box, so its separate height bound can be weaker.

## Would an earlier launch help?

For an additional timing check, the ground velocity on ages one through seven has a bearing within 8192 yaw units of facing at release. That keeps its Z component nonpositive before wall pushes. Each component travels at most a quarter of the release speed times the support's vertical normal, with an extra unit of speed and 0.01 of displacement allowed. The screen splits the required drop region into eight-unit tiles to keep each drop near its own supports. Later ages use the broader 130-unit assumption.

| Arrival | Timings remaining before the direction check |
|---|---|
| Exact | Update 5 quarter 4, update 6 quarters 1–2 |
| Widened | Update 5 quarters 2–4, update 6 quarters 1–4, update 7 quarter 1 |

The first surviving support in each exact case is on 1605. The masks record potential matches. A box can mix incompatible speeds, angles or pushes. Nothing here demonstrates a playable departure. The screen tries ages 1–34. At age 34 and later the last 15 movements all use vertical speed −75, and an assertion checks that every such case fails within that common suffix.

### Why the surviving timings fail with ordinary steering

On 1605, Mario **can face downhill** at these angles. If that triangle also selects the action, its slope yaw is −25633 and the largest separation over the tested incoming facings is 14111. That passes the game's strict 16384 limit for choosing butt slide in `ACT_BEGIN_SLIDING`. The calculation leaves the choice unrestricted if Mario started his ground movement on another face.

The difficulty is traveling far enough in the right direction to leave the bank. The calculator groups possible launch facings in bins of 128 yaw units. Each airborne movement must fit both the launch and the desired rebound, allowing 512 yaw units per turn. Before the two ground wall checks, the quarter displacement must fit the speed, the support's vertical normal and the direction of the uncapped slide velocity. It also has to fit the total distance possible at that speed. The extra allowance is 32 yaw units plus 0.25 position units per axis.

| Rebound | Allowed angle between launch facing and slide velocity | Timings remaining |
|---|---:|---:|
| Exact | 5120 yaw units (28.125°) | 0 of 3 |
| Widened | 1024 yaw units (5.625°) | 0 of 8 |

These angles are tested allowances. Finding the least angle that works would require a successful trajectory.

### Why allow 1024 yaw units?

Consider a positive approach that rebuilds the slide vector along Mario's facing, as in `mario_set_forward_vel` or `update_air_with_turn`. Also allow the ten sideways speed from `update_air_without_turn`. Assume the vector stays intact up to the grounded slide, ordinary finite values, no wind, and a positive friction multiplier at most 1.001.

1. Even at the low end of the widened range, an ordinary launch up to seven updates earlier needs over 298 speed. Before friction this requires over 297. After allowing 10.02 speed for the slope, the incoming vector must have length above 287.
2. In `update_sliding`, writing the stick coefficient as k, the change before renormalization is k times (Z, −X) plus (0, −k²Z). Since |k| is at most 0.05, the change is below 0.0526 times the old length. Renormalizing preserves the direction.
3. The calculator adds the angular allowances for sideways movement, steering and slope, using the arcsines of 10.02/287, 0.0526 and 10.02/297. It checks the sine and arctangent tables and adds 56 yaw units of rounding allowance. That gives 1321.081 yaw units rounded up.
4. The forward-facing branch of `update_sliding_angle` closes up to 512 yaw units. The resulting separation is at most 810 units in the calculation, plus up to eight for angle lookup. The search allows 1024.

An earlier action that independently changes facing or stored velocity could break this assumption. Such a route still has to cross the edge, miss the intervening road and land on 1597 at the right time.

These are static calculator results. The timing test presumes an uninterrupted airborne butt slide up to the first rebound, conventional ground support and no action change, earlier rebound, special vertical movement or velocity reset. It does not settle every way of reaching 1597 or whether a later flight can reach 1541.

## Reproduction

From the PSS proof folder in Ubuntu-24.04, use the same local mesh as [fresh14](fresh14.md).

```bash
p=$PWD/build
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/incoming1597.cpp -o "$p/incoming1597"
cd ../../../build/pss-tyler/corner-study
"$p/incoming1597" > "$p/incoming1597.log"
```

The calculator prints the first support surviving the broad test per timing and a bit mask. Bit zero stands for quarter one. A missing age has no surviving quarter. The final lines give the angle allowance and result after checking the launch vector.

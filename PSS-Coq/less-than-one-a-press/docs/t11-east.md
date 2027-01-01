# Two paths past the eastern edge of pillar 1393

**Mario can slip under the corner.** The [quarter 84 example](t11-cut.md) gets him through and on to a pickup in the calculator. Following the outer edge instead fails the same rebound timing. The corner turns out to matter more than the small difference in speed.

This is a static calculation under the [1033 one-rebound assumptions](t11-corners.md). It does not supply a controller history into 1033. Compare arrivals below +269.942230224609375 with the previous turn bounds in place. The [55 possible takeoff columns](../instrumentation/fast-reset/t11-q133start.txt) put Mario on floor 1028 just before he leaves. Launch speed lies between +260.11676 and +270.961, facing between −13819 and −13440, and Y between −2398.22 and −2394.35. The allowed wall pushes have total length at most 116 through the rebound and zero after it. Two extra travel units cover position rounding. No extra rebound, canceled step or interrupted airborne action is included.

## Where the paths separate

Count four air quarters per movement, starting just after takeoff. Use the **last** crossing into Z ≥ −3300 before the last crossing into Z ≥ −1824 in the [tunnel calculation](t11-corners.md). The [pillar test](t11-pillar.md) uses the preceding endpoint's Z and elapsed time, so it also applies here. Mario either goes west of X −4895 or east of X −4594. In the eastern case Z stays at least −3300 until the tunnel crossing.

The [geometry check](../instrumentation/fast-reset/t11_east.cpp) uses two signed distances, scaled by the common length of their integer normals.

```text
D = 266 (X + 4588) − 154 (Z + 3251)
R = 266 (X + 4434) + 154 (Z + 2985)
```

The front diagonal uses D, the rear uses R. They coincide at Z −2985. Start on the east side and follow Mario to the first air endpoint with Z ≥ −2790 after this crossing.

* **A. Around the outside.** At that endpoint X > −4526. The previous X was greater than −4490. Both points have R ≥ 15300. For example, at exactly Z −2790 the lower bound on X is about −4489.38. Merely clearing the front of the pillar does not suffice.
* **B. Under the corner.** One quarter starts at −4588 < X < −4565 and −3270 < Z < −3251. It ends with Z > −3201 and D < −15300. The velocity yaw on that quarter must be between −7920 and −2913. This branch can avoid the outer-edge condition entirely.

### Why the corner is the only exception here

The two diagonal faces require the larger of D and R to stay at least 15300, unless Mario lands behind the collision strip. Each air probe uses radius 50. The threshold 15300 corresponds to about 49.78 units and leaves slack for normal and position rounding. Every horizontal travel quarter is shorter than 70 before corrections. Within X [−4782,−4180] and Z [−3488,−2602] all possible wall pushes keep X fixed or increase it. The diagonals increase both D and R. A hit on the flat front sends Z back to −3301 or lower. No rear wall is close enough to offset that. A hit on the flat back needs X ≤ −4588 and Z ≥ −2769, which ordinary exterior travel cannot reach. Its preceding Z would be at least −2957, with X > −4490, and less than 70 of westward movement is available.

Those probe ranges include the preimages of a first violating endpoint. A previous endpoint has X > −4594, the current violation needs X ≤ −4376, and one quarter plus all pushes and rounding costs less than 188. At the initial crossing itself the eastern endpoint gives the X lower bound. Air probes at offsets 150 and 30 see the same point if the first did not touch. If either hits a diagonal the result is exterior. Otherwise, in the checked strips, a point inside the 15300 threshold would necessarily have been detected.

The [saved checks](../instrumentation/fast-reset/t11-east.txt) test the surface lists, front face and both diagonal strips with binary32 intervals. The early strip near the triangle seam needs a separate check of each representable Z, all 70 integer columns enclosing the 55 launch columns, and quarters 79–83. The only lower-probe miss among 21,504,350 checks is at quarter 83. The upper probe meets triangle 1390 at Y −3062.850830078125. Another 4,301,150 paired checks close the end of the flat face. Before quarter 79 even the relevant edges are too far away. At these quarter numbers air height is launch Y + 741 − 18.75 times the quarter number.

Once exterior, a single step cannot cross from +15300 to below −15300. At most 70 × 307.37 plus 30 of scaled rounding error is available. The first violation can therefore only start short of Z −3251 and cross the tip. Getting past the flat front requires Z > −3201. Combining the 70-unit step limit with D < −15300 gives the box for B. The flat front rules out X ≤ −4588 on its preceding endpoint. For an ordinary crossing of Z −2790 the previous Z is at least −2978. If the new X is at most −4525, the westward change exceeds 35. Diagonal corrections add at most 0.58 times their eastward push to Z. Thus Z advances by less than 70 × √(1 + 0.58²) − 35 × 0.58 + 0.1, which is below 63. This keeps that endpoint inside the tested rear strip through Z −2727. Higher Z with X > −4525 already satisfies the rear threshold.

### The approach to B

For a preceding endpoint through quarter 97, forward position boxes stop at the first wall that might help. Backward boxes allow the full correction budget. Only 1374, 1388 and 1390 survive, all pushing toward positive X or negative Z. Neither component helps reach the corner. Turning from the closest launch heading also costs speed. For movement i and final yaw a in the corner range, a conservative speed ceiling is

```text
270.961 + 0.16 i − 0.75 ((13440 + a − 1.01 i) / 512)² / i.
```

This follows from the [stick budget](t11-road.md), the inequality √(1−u²) ≤ 1−u²/2 and Cauchy’s inequality for the sum of the turn costs. It puts the crossing yaw between −7728 and −3441 through this cutoff. Twelve projections of the position retain the possible launch and terminal headings simultaneously. For a trial crossing velocity with west and downhill components w and z per quarter, the preceding distances east of X −4588 and short of Z −3251 are nonnegative. Their weighted sum with coefficients 266 and 154 can be at most 266w + 154z − 15290, and the Z distance is at most z − 49.99. The code grants each projection the most favorable distances within those limits. Decreasing launch speed by one unit reduces each positive upper projection by at least 1/275 of itself since all the applicable speed ceilings are below 275.

| Quarter just before cutting through | Necessary next yaw | Necessary launch speed |
| --- | ---: | ---: |
| Through 83 | Excluded | — |
| 84 | −7680 through −6689 | ≥ +266.8607 |
| 85 | −7680 through −6385 | ≥ +263.9732 |
| 86 | −7680 through −6209 | ≥ +261.1465 |

These are necessary conditions, rounded outward. Only quarter 84 in the table has a demonstrated continuation here.

## The road after the rebound

At impact and through the next ten full updates, **−6819 ≤ X ≤ −5895** in the following cases. For 23–25 movements left, require rebound Z between −1007 and 774. For 26 left, require rebound quarter 128–131 and Z between −1668 and −1083. Use the earlier [floor and snap checks](t11-road.md). The post-impact displacement limit is 282 per update, including the freefall sideways component. At each quarter the projected Z is bounded both from the bounce column and backward from Z ≥ 5653. Height follows from that same column and the rebound's +37.5 initial vertical velocity.

Even 116 units of wall correction at impact cannot supply four extra Z units here. After subdividing the height and column ranges, only the two straight side walls can act at the probes. At least one probe covers each possible crossing of the radius-50 strip. The floor's footprint keeps the rebound on the inside or in that strip. Once on the inside, a quarter cannot cross the 100-unit strip in one move. This gives the two X bounds. The checks use 8,146 subregions for 23–25 updates and 666 for 26.

## Testing the ordinary turn

The [time-resolved calculation](../instrumentation/fast-reset/t11_q133.cpp) uses the same weighted travel and turn prices as the [earlier crossing test](t11-corners.md). It tests rebound quarter 133 and 25 further movements. The two crossing quarters are the first arrival at Z ≥ −2790 after passing the pillar and the last arrival at Z ≥ −1824 through quarter 128. For every second crossing from quarter 104 through 128, the first lies from quarter 40 through 17 quarters before the second, with an upper cutoff of 110. These are generous bounds from distance and the shared 118-unit allowance. They leave 1,499 timing pairs. The calculation also checks X at the end of the eighth movement after impact.

| Movements after impact before freefall | Timing pairs left for A | Weakest checked requirement at launch, rounded down |
| ---: | ---: | ---: |
| 12 | 0 | +271.1057 |
| 13 | 0 | +271.3139 |
| 14 | 0 | +271.0799 |
| 15 | 0 | +271.0034 |
| 16 | 0 | +271.2614 |
| 17 | 0 | +271.1643 |
| 18 | 0 | +270.9779 |

An earlier exploratory sweep left 13 pairs in the 16-movement row. The updated weights in the [reproducible calculation](../instrumentation/fast-reset/t11-q133.txt) exclude every one of them. Each row needs more than the launch ceiling of +270.961. This covers **only A at this rebound time**. The [successful cut](t11-cut.md) takes B and uses the 16-movement timing.

## Can going around the outside beat the corner cut?

**No, within this model.** The [corner cut costs +268.899719](t11-clock.md). The ordinary eastern passage needs at least **+268.9281005859375** on arrival. This is a necessary speed, with no claim of success at that value.

The [ground calculation](t11-corners.md) finds that an incoming speed strictly below +268.9281005859375 leaves less than +269.871 at takeoff. The [expanded calculation](../instrumentation/fast-reset/t11_east_price.cpp) checks this cap for every one of the 102 rebound and freefall timings. It reuses 52 exclusions from the earlier crossing test and five more from the ordinary table above. For each of the remaining 45 timings it checks the same 1,499 possible pairs of crossings. A single inequality often handles a whole interval of crossing times. Where it falls short, the calculator splits the interval and tries again.

For 23–25 movements left after the bounce the check prices the downhill distance needed to start freefall. For 26 left it instead requires enough downhill travel to reach the pickup area at Z ≥ 5653, even allowing the bounce at the farthest possible Z in that row. This last step removed the seven cases that survived the freefall check alone. Both calculations also restrict X at impact and eight movements later. [All 102 rows](../instrumentation/fast-reset/t11-east-price.txt) clear the cutoff. The numerical checks are external to Rocq and use the same launch patch, wall correction allowance and movement rules as before. The diagonal cut remains separate.

## Reproduce

With the [static tables](rail-all.md#reproduce-the-result) in place, run from the PSS project directory in Ubuntu.

```bash
f=instrumentation/fast-reset
for name in t11_east t11_q133 t11_gains t11_east_price
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
./t11_east
./t11_q133 ../../instrumentation/fast-reset/t11-waiting.csv --ordinary
./t11_gains ../../instrumentation/fast-reset/t11-waiting.csv @269.942230224609375 269.871
./t11_east_price ../../instrumentation/fast-reset/t11-waiting.csv ../../instrumentation/fast-reset/t11-corners.txt
```

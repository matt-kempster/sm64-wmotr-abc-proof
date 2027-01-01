# What a western finish costs on rail 1033

**Going west of the striped pillar needs at least +267.399444580078125 incoming speed under the one-rebound model.** The [earlier estimate](t11-price.md) allowed +265.050811767578125. Keeping the push directions, the approach angle and the remaining pickup distance together raises that bound by 2.3486328125.

The comparison uses the [1033 patch and motion assumptions](t11-corners.md). Start with a fresh grounded slide, leave on quarter four, keep ordinary airborne movement with at most 116 units of total horizontal correction up to and including one rebound and no correction afterward, then enter freefall above a live floor and meet [BBMaths's immediate pickup test](box-star.md). The lower bound is conditional. No player history is known at that threshold. [The eastern cut](t11-window.md) works in the calculator from a different starting speed. [JP controller replays](t11-rails-jp.md) reach the rail without delivering the required motion.

## Why the old cheapest timing no longer leads

A timing such as 131/26/18 means air quarter 131 for the rebound followed by 26 movements, the first 18 still in airborne slide. Speed on arrival is measured before spending the ground input on 1033. Launch speed is measured afterward.

| Rebound | Timings in this comparison | Necessary launch threshold used | First incoming speed still open |
|---|---:|---:|---:|
| Through quarter 131 | 43 | +268.28630 | +267.399444580078125 |
| Quarter 132 | 8 | +268.48158 | +267.586700439453125 |
| Quarter 133 onward | 51 | First west crossing [excluded](t11-late.md), east then west [above +269.65](t11-price.md#what-if-mario-crosses-twice) | Cannot improve on the first row |

The [sweep](../instrumentation/fast-reset/t11-westline.txt) checks the 43 earlier rows again, without importing the prior lower prices. The cheapest is 131/26/18 in the later crossing band. The two bands use the same necessary travel and tunnel timing tests as the [previous calculation](t11-price.md). The last crossing over Z −3300 before entering the tunnel has to satisfy the [pillar exclusion](t11-pillar.md) regardless of any earlier crossing. The previous endpoint is below that Z level, the time bounds are unchanged and the same probe restrictions apply. The 43-row test grants the complete correction allowance before the pillar, across the tunnel or at the best available stage of the calculation. The row thresholds are rounded down before scanning the possible ground turns, magnitudes and speeds again.

## A stronger check for quarter 132

For the eight remaining quarter-132 timings, use W = −X, so moving west increases W. A last western passage near the pillar must reach W at least 4895. Its preceding endpoint must still have Z below −3300. Part of the problem is that the best turn to get that far west can cost too much speed to reach the star.

* **Ordinary first crossing through quarter 92.** Apply the [early wall and heading tests](t11-late.md#checking-the-walls). With no previous westward push, Mario needs the west displacement before the crossing quarter's air corrections. Earlier walls cannot add west or downhill distance. Even with the most favorable turns, the heading required at this crossing keeps raw movement westward through the impact. The [extended mesh check](../instrumentation/fast-reset/t11_westmesh.cpp) lowers the rebound Z limit from −790 to −970, below the most uphill possible quarter-132 rebound. The [wall list](../instrumentation/fast-reset/t11-westmesh.txt) finds that every later eastward push sets X no farther east than −4976. Reaching the flat back face at X ≥ −4895 is therefore impossible. The rear diagonal can add less than 0.499 downhill per unit of push. Eastward normals are horizontal and can add only 0.08 per unit to the weighted pickup score. Even allowing all 116 push units, the total contribution is at most 57.884.
* **Earlier push from 1396 or 1397.** Use the [front-face test](t11-late.md#checking-the-walls) at that earlier contact instead. Mario needs raw W at least 4875 and raw Z at least −3251. At least 97 correction units are consumed bringing Z back below −3300. Grant all remaining 19 in the best direction.
* **East, then west by quarter 92.** Retain the [four-quarter separation](t11-price.md#what-if-mario-crosses-twice) and 301 units of change in W. Require Z at least −3300 at the eastern crossing and below −3300 just before crossing west. Allow the entire wall budget in any direction. The calculation tries every earlier eastern crossing from quarter 79 through four quarters before the western one.
* **Quarter 93 or later.** Use only the post-push western endpoint and the preceding Z restriction. Grant the full 116 units in any direction at the most favorable time. This covers repeat crossings as well. Quarter 109 is already generous. With 22 quarters left after the preceding endpoint, even 70 per quarter plus 118 in corrections and rounding falls short of reaching Z −970.

The [calculator](../instrumentation/fast-reset/t11_westline.cpp) prices both W and Z before the crossing, then uses downhill distance minus a small westward penalty to the pickup disk. For the ordinary and later cases, let A and B be nonnegative early weights with B ≤ 1. Use A for west travel through the tested quarter, B for downhill travel through the previous quarter, then −0.08 for west and 1 for downhill. Thus the required sum, before rounding and correction, is at least

```text
(A + 0.08) × 4895 + (1 − B) × 3300
+ 5770 − 0.08 × 6385 − 117.001 × sqrt(1 + 0.08²)
+ A × initial X − B × initial Z.
```

This includes the whole disk. It does not assume that Mario aims at the center. The [55 launch envelopes](../instrumentation/fast-reset/t11-q133start.txt) keep the starting point, yaw and launch speed linked. The checker uses the [earlier heading cost](t11-late.md#keeping-speed-and-turning-together) with movement-dependent prices on the low four yaw bits. It bounds the remaining travel at both endpoints of each speed interval, as in [the affine calculation](t11-price.md#keeping-the-turn-and-the-travel-together). Negative projections use the guaranteed lower end of actual speed. During freefall the heading stays fixed and the forward and sideways choices must share the same stick.

The weakest separate quarter-132 result is +268.481598288 launch at crossing quarter 93. The calculation here grants a generous correction in any direction on that row. The printed 999 denotes rejection or a branch already included in the later crossing test. Rocq proves local travel and steering rules, including [the affine propagation rule](../proofs/RailPrice.v). The mesh checks and numerical values here remain external calculator results.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) from the PSS project in Ubuntu.

```bash
f=instrumentation/fast-reset
for n in westmesh westline
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/t11_$n.cpp" -o "build/t11-static/t11_$n"
done
cd build/t11-static
f=../../instrumentation/fast-reset
./t11_westmesh > ../westmesh.txt
./t11_westline "$f/t11-waiting.csv" "$f/t11-q133start.txt" > ../westline.txt
for n in westmesh westline
do
    diff -u --strip-trailing-cr "$f/t11-$n.txt" "../$n.txt"
done
```

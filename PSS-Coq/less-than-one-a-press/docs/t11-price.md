# What the last flight costs at 1033

A finish that beats the [corner example](t11-clock.md) would still need **at least +265.050811767578125 incoming speed**. For that example’s rebound and freefall times (133/25/16), the lower bound rises to **+265.279296875**. The cheapest case left by this test uses the **west** of pillar 1393 at 132/25/18. No trajectory has been demonstrated at either lower bound.

These are conditional calculator bounds within the [one-rebound model](t11-corners.md). Start on the same 1033 patch with incoming yaw and slide direction as in that model. Allow all ground turns, heading changes in the air, and a total horizontal wall correction of at most 116 through impact and zero after it. Require ordinary unbroken movement, live floor at freefall and the immediate pickup. The comparison uses the earlier lower bound and the [55 linked takeoff columns](../instrumentation/fast-reset/t11-q133start.txt). These results do not establish entry from the level or cover every way of reaching the box.

## What survives

The calculator keeps the same 102 timing triples. The first number is the air quarter of the rebound, the second counts movements after it through pickup position, and the third counts the ones still using airborne slide. Compare incoming speeds at or below +268.89971923828125, hence launch below +269.871 by the [ground turn check](t11-east.md).

| Passage | Necessary launch threshold before rounding | How to read the result |
| --- | ---: | --- |
| West, all timings | 265.765441707 | 132/25/18, crossing quarter 89–109. The first unresolved incoming float is +265.050811767578125. |
| East, ordinary exterior A | — | The [east check](t11-east.md) excludes all 102 timing rows. |
| East, corner B by quarter 84 | — | The [early corner test](t11-clock.md) needs at least +268.80767822265625 incoming. The [quarter 84 refinement](t11-clock-focus.md) raises it to +268.812896728515625 for that quarter. |
| B from quarter 85, full comparison | 264.417173258 | The first pass relaxes the later travel too much to establish the strongest result. |
| B from quarter 85, incoming at most +265.5 | 266.081635769 | 133/25/16, precursor quarter 88–91. The first unresolved incoming float is +265.279296875. |

The last row works by contradiction. At or below +265.5 use the tighter movement-22 bounds. Above +265.5 the conclusion on **incoming** speed holds immediately. The corresponding launch threshold in the last row applies only inside the lower-speed test. The ground calculator rounds the necessary launch speed down to five decimals and then subtracts another 0.00001. It checks all ground turn intervals again. The first unresolved turn bins are +3856 on the west and +3808 on B with full stick available.

In the [full sweep](../instrumentation/fast-reset/t11-price.txt) and the [lower-speed sweep](../instrumentation/fast-reset/t11-price265.txt), 999 marks a rejection. W82 and W89 split crossing quarters 82–88 and 89–109, shortened to 98 for late rebounds. B85 through B87 use individual precursor quarters, B88 uses 88–91 and B92 uses 92–109. The three hexadecimal digits at the right record surviving tunnel crossing windows for B85, B86 and B87. Bits 1, 2, 4 and 8 allow quarters 104–111, 112–113, 114–115 and 116–128 respectively. For example, 133/25/16 has eec in the first pass and 000 in the second. The lower-speed test still leaves B88. A surviving bit means that inequalities alone did not reject the passage.

## Keeping the turn and the travel together

Use west distance W = −X and downhill coordinate Z. Each [calculator](../instrumentation/fast-reset/t11_price.cpp) row tests several weighted combinations of necessary progress to the pillar, tunnel, rebound, seventh movement after impact and pickup. The last objective includes the disk of radius 117.001 centered at W 6385, Z 5770 and the separate downhill requirement for a live floor. The impact and seventh movement use W in [5895,6819] when both sides were verified in the east calculation and [5845,6870] otherwise. If the coefficient on the tunnel Z position is negative, use the earlier quarter with Z below −1824 for the negative coefficient. The position test for W stays on the crossing itself.

Use the largest applicable projection of a unit wall correction times 116, plus two travel units for rounding. Through precursor 97 no earlier push can add west or downhill progress in B. At the tunnel and through the rebound, the mesh check bounds the positive Z component of a push by 0.029 of its length. Both the crossing and rebound have W at least 5845 and lie at most 37 quarters apart with under 70 raw travel each. Even granting 118 more units, the maximum possible eastward detour is half that total distance. The Z interval follows from the crossing, the rebound range and how few quarters can remain after quarter 128. The enlarged wall check covers X at most −4300, Y from −4600 to −2500 and Z from −2300 to 2400.

Work backward, allowing all feasible changes between bins of 16 headings. In a bin use adjusted speed equal to speed plus 0.002 times the low four yaw bits. Keep a line above the remaining projected displacement. At a turn, apply the [steering cost](t11-road.md) to both endpoints of the speed interval. Compare all choices at both endpoints and interpolate. Negative travel coefficients use the lowest speed in the interval. Partial movements are charged only for quarters traveled. At freefall the remaining heading is fixed and the forward and sideways stick allowances share one disk.

For B85–87 there is an extra test. At movement 22 use the [heading-specific speed ceilings](../instrumentation/fast-reset/t11-clock-cap.txt) or the [tighter table](../instrumentation/fast-reset/t11-clock-cap265.txt) for incoming at most +265.5. Keep the same heading for the rest of that movement. Allow 0.001 extra speed plus up to 0.03 for the adjusted yaw. Use the entries for budget 116, then generously allow the full wall budget again for the remaining trip. This rejects many more timing windows without needing to reconstruct the precise earlier pushes.

## What if Mario crosses twice?

The [late west test](t11-late.md) uses a first crossing. The east test uses a last crossing. For rebounds at quarter 133 or later the gap between them matters if Mario crosses east, retreats below Z −3300 and later crosses west. The body check at quarter 132 still needs Z above −790, so the west crossing must occur by quarter 98.

East to west costs over 301 units of X. In three quarters total travel cannot exceed 328, even with corrections. That leaves less than 140 for variation in Z. Before the first westward push, an interval check on the walls in X [−4806,−4567], Y [−4000,−2700], Z [−3440,−2972] finds no such push. Three raw quarters cannot supply the X distance. Thus the two crossings must be at least four quarters apart.

The calculator allows the eastern crossing from quarter 79 and checks every later western crossing through 98. It charges for reaching the east crossing, the 301 westward change, staying below the Z threshold immediately before crossing west and then advancing at least 2510 in Z by quarter 132. It allows 118 total units of correction in any direction. The weakest result is **+269.654531 launch** at crossing quarter 90. The table uses the weaker +269.65 even on rows already rejected for a first western crossing. This qualification leaves both reported incoming bounds intact.

## Proof boundary and reproduction

[Rocq](../proofs/RailPrice.v) proves the one-tick interpolation and propagation rule for JP and US steering given the step cost, speed interval, projected travel and tail bounds. It does not verify the external tables, geometry or resulting numerical cutoffs. The selected audit included `rail_price_checked` and `rail_lip_checked`, with the integrated theorem checked as well.

Use the [static calculator data](rail-all.md#reproduce-the-result) from the PSS project in Ubuntu.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/t11_price.cpp" -o build/t11-static/t11_price
cd build/t11-static
f=../../instrumentation/fast-reset
for c in '' 265
do
    ./t11_price "$f/t11-waiting.csv" "$f/t11-q133start.txt" "$f/t11-clock-cap$c.txt" "$f/t11-corners.txt" > "../price-main$c.txt"
    diff -u --strip-trailing-cr "$f/t11-price$c.txt" "../price-main$c.txt"
done
```

# A later way through the pillar

**The 1033 patch works at +268.246978759765625 incoming in the static calculator.** The approach gets through one quarter later than the [earlier corner cut](t11-clock.md). The last input before Z can be the centered stick. That removes dependence on the missing final camera angle.

This is a conditional finish. It starts with a grounded butt slide on the small 1033 patch and inherits A. The camera up to movement 58 comes from the archived example. A controller history that brings Mario to the required position with this speed, action, heading, stored slide direction and camera remains unknown.

## What changes on the way to the box

Use the minimum X and maximum Z of the [1033 patch](t11-lip.md). Mario is at (680.325562, −2348.81909, −5775.39453), facing −13863 with stored slide yaw −14480. The incoming speed in this report is measured here, before spending one grounded slide update. Ground stick (−118,−52) means a +3157 turn at the archived camera yaw +992.

| Event | Observed in [program 1](../instrumentation/fast-reset/t11-quarter85.txt) |
| --- | --- |
| Ground quarter four | Takeoff at X 429.718048, Y −2397.87207, Z −5711.96973. Speed +269.162415, yaw −13800. |
| Air quarter 85 | X −4585.7265625 and Z −3251.04125977. Speed +263.368073, yaw −7376. |
| Air quarter 86 | X −4628.50292969 and Z −3200.98779297. The front wall misses by about 0.012 in Z. Mario is already behind the narrow collision strip on the diagonal. |
| Air quarters 93 and 114 | Wall 1402 at the back of the pillar, then 770 at the tunnel. Combined correction length 98.34692640. No later push. |
| Movement 34, quarter one | Rebound on 1417 at (−6463.56641, −4140.51025, −651.617371). Speed +258.224274, yaw −3773. |
| After movements 49 and 50 | Floor clearance rises from 499.534 to 500.820. Movement 51 starts in freefall over 778. |
| After movement 59 with the stick centered | (−6404.61914, −4403.01025, 5655.41357). Distance 116.253859 from the center of the 117-radius pickup region. Z can initiate the ground pound. |

This resolves the simultaneous timing question for 133/25/16 under the stated assumptions. The corner, two pushes, one rebound on quarter 133, sixteen more steering movements, freefall and the [early pickup conditions](box-star.md) all work on the same computed flight. The rebound timing by itself would not have shown that.

The [calculator](../instrumentation/fast-reset/t11_quarter85.cpp) freezes two programs, including a more forgiving one in the last input. For each one it checks relative turns and raw controls separately. It starts at the [earlier necessary bound](t11-corners.md), runs each successive binary32 incoming speed at the same position and requires the same quarter 85 passage, 1417 rebound, freefall on 51 and pickup on 59. The displayed first speeds agree in both interpretations.

| Program | Ground stick | First success with neutral on 59 | Full-stick bins working there | Speeds compared per interpretation |
| --- | --- | ---: | ---: | ---: |
| 0 | (−128,−59) | +268.40484619140625 | 4096 / 4096 | 278,979 |
| 1 | (−118,−52) | +268.246978759765625 | 2372 / 4096 | 273,905 |

The first figures are exact only for the named program, corner and passage tests. The second program was scanned up to and including +268.25. No speed in that scan worked with all full-stick directions. At its first success **neutral works for every camera angle**. As a separate check, for each of 65,536 possible final camera angles at least one of straight up or straight down at full magnitude works. In freefall the game’s `update_air_without_turn` keeps the facing. A neutral stick drops the analog acceleration and sideways speed, while the ordinary 0.35 approach and 1.0 high-speed loss still apply. The calculator retests all four quarters, floors, ceilings, walls and the pickup under that input.

## How late can the cut be?

Call the last air quarter in front of the diagonal the **precursor**. In program 1 that is 85. The actual crossing is the next quarter, 86. In the [ordinary 1033 model](t11-price.md), **a cheaper corner cut must have precursor 85 or 86 and incoming speed above +266.125**. The [earlier precursors](t11-clock.md) already need more than the new successful program. This lower bound concerns the corner. A western path uses a different calculation.

| Precursor | Rebound and steering timings left out of 102 at the previous +268.89971923828125 comparison | At or below +266.125 |
| --- | ---: | ---: |
| 85 | 16 | 0 |
| 86 | 5 | 0 |
| 87 through 97 | 0 | 0 |
| 98 or later | 0 | 0 |

The 16 timings for 85 are 132/25/14–19, 133/25/14–18 and 134/25/14–18. Precursor 86 leaves only 133/25/14–18. Earlier checks supply the timing list and already closed cells. The [full comparison](../instrumentation/fast-reset/t11-window.txt) and [lower comparison](../instrumentation/fast-reset/t11-window266.txt) print the columns 85 through 97 in order. A dash marks an earlier exclusion. Each number is a normalized margin on a weighted sum of displacements. Values less than −0.001 reject a cell. The code clips very negative values at −999 for display. A positive number leaves the test inconclusive. These numbers are not speed deficits.

### How the two halves are joined

The [prefix calculation](../instrumentation/fast-reset/t11_seam.cpp) extends the [movement 22 test](t11-clock.md) through movement 25. It bounds speed in each bin of 16 yaws **on the cutting movement**. A precursor m uses floor(m/4) full movements followed by (m mod 4) quarters of that cutting movement. The next quarter retains its heading and speed. Use the two necessary changes on that quarter from the [east geometry check](t11-east.md), the 50-unit downhill advance and passage behind the diagonal. Through 97 the only possible earlier corrections point either straight uphill or east and uphill. The support calculation maximizes over those directions using an extra 0.00001 of normal allowance and two units of position error. Each published speed includes 0.0001 of extra allowance before decimal formatting. The 250 floor is a generous allowance for lower speeds, not a measured state.

Crucially, earlier correction is no longer free on the second half. Check cumulative budgets of 0, 10, 20, …, 110 and 116 units. If 20–30 were spent, for example, allow the prefix speed for 30 and give the remaining trajectory at most 96. The resulting intervals cover the whole continuous range and always err in Mario’s favor. With no correction, speed on the cutting movement is at most +264.922 for 85, +262.880 for 86 and +260.198 for 87 at the old comparison. For 88, allowing all 116 units can raise the estimate from +258.367 to +263.401, but it then leaves little correction to reach the tunnel.

The [remaining travel test](../instrumentation/fast-reset/t11_window.cpp) works backward through each surviving crossing quarter of the tunnel, the rebound and seven movements beyond it, the freefall clearance requirement and the final pickup disk. It uses the same weighted endpoints as [the earlier calculation](t11-price.md), including the mesh restriction on downhill pushes inside the tunnel. It allows the remainder of the cutting movement only. For each state it uses the speed for the same heading bin and same budget band as the prefix. The speed coordinate adds 0.002 times the low four yaw bits and allows the most favorable residual change consistent with a turn at most 512. For a turn d, the forward gain is bounded above by 1.5 times the square root of 1.000005 minus the square of max(0, |d|−1.003)/512, then reduced by 1.34992. This uses the [air steering bounds](t11-late.md). A further 0.0301 is allowed on reading each speed, including the residual adjustment. Positions used in the support test have up to two more units of accumulated rounding allowance.

For 98 or later the only cases left by the earlier summary have rebound 130 or 131 and 26 remaining movements. The cut requires turning from at most −13440 to at least −7920 by movement 28 even at the last possible precursor. Cauchy’s inequality gives speed through movement 33 below 269.871 + 0.16 × 33 − 0.75 × ((5520 − 1.01 × 28)/512)² / 28, which is less than 272.2. From X above −4588 and Z below −3251, the distance to X at most −5895 and the earliest rebound Z in each row exceeds the remaining quarter travel even with 118 units for corrections and rounding.

These are external finite checks. [RailPrice](../proofs/RailPrice.v) proves a local interpolation rule. It does not verify these numerical tables, collision certificates or the full game execution. A minimum across unrestricted turns is still open.

## Can a tunnel collision rescue a slower arrival?

**At +266.75 incoming or below, none of the remaining corner timings survives.** The [last-contact check](t11-clock-last.md) shows that the approach to quarter 85 or 86 has no wall correction. At that cutoff the [speed table](../instrumentation/fast-reset/t11-clock-clear266.75.txt) grants the two precursors at most +250.0001 and +261.23922 respectively. The first figure includes the conservative 250 allowance for lower speeds. The [travel check](../instrumentation/fast-reset/t11-window-portal.txt) leaves 0 of 16 timings for 85 and 0 of 5 for 86. The first unresolved binary32 incoming value is **+266.750030517578125**. This is a necessary condition. It does not say that any flight succeeds there.

Raising the comparison to **+266.8125** leaves [seven timing rows open](../instrumentation/fast-reset/t11-window-portal266.8125.txt). These are all precursor 85 with a rebound on quarter 133 and 14 through 18 more sliding movements, or quarter 134 and 15 or 16 more sliding movements. Each needs 25 total movements after the rebound. The [prefix](../instrumentation/fast-reset/t11-clock-clear266.8125.txt) now allows +260.40136 at 85. No trajectory at this speed is established.

The improvement comes from checking **where** Mario could use wall 770. That wall pushes west inside the tunnel. Counting the push toward getting into the opening gives him too much help.

Use W = −X. For each possible last crossing of Z −1824 on quarters 112 through 116, the [geometry check](../instrumentation/fast-reset/t11_portal.cpp) tracks possible probes before and on the crossing. For all other crossing times the older inequality suffices. The quarter after the corner must advance more than 49.99 downhill, so the speed on movement 22 exceeds 235. With up to seven steering updates left, every raw step through this crossing still moves west and downhill. The [mesh results](../instrumentation/fast-reset/t11-portal.txt) check each possible wall direction, using the speed loss limit of 2.86 per update to keep Mario clear of lower rails.

* **On the crossing itself**, Mario must already have W at least 5845 before corrections. Otherwise his only chance of a positive W push is 758 or 770. That requires W at least 5795 and Z above −1778.1. The preceding quarter is below −1824 and raw travel is under 70. In that narrow strip the upper probe must also hit 768 and send Z to −1828. No other push there can increase Z. This contradicts the crossing.
* **If he contacts 758 or 770 earlier**, he must return from Z above −1778.1 to below −1824 by the quarter before the crossing. Raw travel only increases Z. Every push that decreases Z in the remaining strip is straight uphill. Even with two units of rounding allowance this costs more than 43 of the 116 units, leaving at most 73 to use freely.
* **With neither earlier contact**, any push before the crossing that helps westward travel has west and absolute downhill components at most 0.86684 and 0.49860 of its length. The tunnel and rebound calculations still allow a push on the crossing toward a later goal.

For nonnegative west weight through the opening and nonnegative Z weight just afterward, the new test takes the larger of the two earlier-contact allowances. It measures west travel up to the uncorrected crossing point, then gives the crossing probes the later west weight. The Z weight on the crossing is nonnegative, so the crossing probes cannot improve the Z contribution. The other weight choices retain the older, more generous allowance. The geometry and finite travel calculations are external to Rocq.

## Reproduce

From the PSS project with the [static data](rail-all.md#reproduce-the-result) in Ubuntu, regenerate the intermediate speed tables locally. The second test reuses the earlier exclusions in `t11-price.txt`.

```bash
f=instrumentation/fast-reset
for name in t11_seam t11_window t11_quarter85
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
f=../../instrumentation/fast-reset
./t11_quarter85 "$f/t11-waiting.csv" scan > ../quarter85.txt
./t11_seam "$f/t11-waiting.csv" > ../seam.txt
./t11_seam "$f/t11-waiting.csv" 266.125 > ../seam266.txt
for c in '' 266
do
    ./t11_window "$f/t11-waiting.csv" "../seam$c.txt" "$f/t11-price.txt" > "../window$c.txt"
done
for name in quarter85 window window266
do
    diff -u --strip-trailing-cr "$f/t11-$name.txt" "../$name.txt"
done
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -I. -I"$f" "$f/t11_portal.cpp" -o t11_portal
./t11_portal > ../portal.txt
./t11_window "$f/t11-waiting.csv" "$f/t11-clock-clear266.75.txt" "$f/t11-price.txt" portal > ../window-portal.txt
./t11_window "$f/t11-waiting.csv" "$f/t11-clock-clear266.8125.txt" "$f/t11-price.txt" portal > ../window-portal266.8125.txt
for name in portal window-portal window-portal266.8125
do
    diff -u --strip-trailing-cr "$f/t11-$name.txt" "../$name.txt"
done
```

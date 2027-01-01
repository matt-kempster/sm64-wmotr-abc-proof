# Why a push cannot help just before the two remaining pillar cuts

For precursor 85 or 86, **the approach to the corner has to be clean**. Under the [existing ordinary east-side conditions](t11-east.md) a previous correction cannot move Mario into the tiny gap. This allows the [later travel calculation](t11-window.md) to use just the zero-prior-correction row and leave the entire 116 units for the rest of the flight.

This argument concerns the part through the precursor. The next quarter passes through the gap. Subsequent pushes from 1402 and 770 are still possible, as [the cheaper flight](t11-window.md) shows.

## Consider the final contact before the gap

Write m for 85 or 86. The [earlier calculation](t11-east.md) gives the following necessary conditions.

- At m, X is greater than −4588 and Z is below −3251. On m + 1, Z exceeds −3201 and D = 266(X + 4588) − 154(Z + 3251) falls below −15300.
- Each of these two quarters belongs to air movement 22, so they use the same velocity. Facing is between −7680 and −6385 for m = 85, or −7680 and −6209 for m = 86. The [speed bound](t11-late.md) from the available launch and steering gives at most +270.20 at this movement for the present incoming range. In particular downhill travel is less than 58 per quarter and the precursor Z must be above −3261.11.
- The only possible earlier contacts are 1374, 1388 and 1390. The first two push uphill only, the third east and uphill. None helps the required X and Z motion.

The [last-contact check](../instrumentation/fast-reset/t11-clock-last.cpp) counts the position at a body probe before a movement as the endpoint of the immediately preceding quarter. The candidate walls are too far away through quarter 75. Even allowing 70 per quarter plus 118 in corrections and rounding gives 5368, less than the distance from the nearest launch bounds X ≥ 427.59 and Z ≤ −5704.06 to the conservative front contact column X ≤ −4374 and Z ≥ −3301. For a prior contact only on a flat wall, X ≤ −4588 and Z ≥ −3301 give an even longer distance. From 76 through m at most three changes of steering, each at most 512, separate the velocity from movement 22. All remaining steps travel west and downhill.

A last probe touching just the flat walls cannot work. It requires X ≤ −4588 and leaves that coordinate unchanged. Thus consider a last probe touching 1390, allowing zero, one or two simultaneous flat faces. The checker verifies the projection limits on all three walls and covers both 24 and 50 radii. It uses the same input position for the simultaneous corrections. It allows up to 116.01 in summed lengths to cover the 116 budget with rounding.

The three cases for the corrected position are disjoint in time.

1. **On m itself.** D must already be below 7100. A 70-unit step can reduce it by at most 70 times the length of (266,154), with another five units of D allowance.
2. **One quarter earlier.** To advance over 50 in Z at the crossing, Mario must also travel more than 33 west on the preceding quarter. The last push must therefore leave X above −4555 and Z below −3300.998 but above −3319.11.
3. **At least two quarters earlier.** Even allowing the previous movement to differ by 512 yaw and to be 0.16 slower, the final two quarters travel more than 63 west. The push must leave X above −4525 and Z below −3300.998.

The [result](../instrumentation/fast-reset/t11-clock-last.txt) closes all three cases in 108,306 subdivision calls. The unrounded velocity constraints gave at least 33.9597 and 65.4048 westward units respectively. Both are comfortably above the relaxed thresholds. These are conditional external calculations under the pillar geometry, clock and wall assumptions. They do not rule out other movement actions or canceled steps.

## Speed available to the rest of the flight

The [refined prefix](../instrumentation/fast-reset/t11-clock-clear.cpp) keeps the [earlier speed projection](t11-window.md#how-the-two-halves-are-joined) and applies two additional restrictions. It uses 0.022 of arithmetic travel allowance per coordinate through m, from at most 86 times (1/4096 + 1/262144) for each velocity product and position addition. This works because there is no intermediate wall correction. The strict crossing of two representable Z thresholds also requires an advance above 50.00035, as in the [quarter 84 estimate](t11-clock-tight.md#steering-and-rounding).

For each intermediate facing bin, the cost of turning from the allowed launch range limits available speed. The same reasoning works backward to a required final speed h and the allowed final yaw range. Let d be the least distance in yaw units from one range to the other across n movements. Subtract at least 0.75 × (max(0,d − 1.01n)/512)² / n from the total possible gain using the [air steering inequality](t11-road.md). The forward estimate grants +0.151 per movement before this subtraction. The backward estimate grants +0.16. If the final speed is below h, h itself already bounds it. Otherwise apply the backward constraint to the projection and take the larger of its result and h. Each nonnegative speed price gives a separate upper bound, so the calculator keeps their minimum. The output floor of 250.0001 is an allowance for slow speeds. A listed ceiling does not establish that Mario can attain it.

| Incoming upper limit and table | Maximum reported speed at 85 | At 86 |
|---|---:|---:|
| [+268.25](../instrumentation/fast-reset/t11-clock-clear268.25.txt) | 264.198121 | 262.435529 |
| [+267.5](../instrumentation/fast-reset/t11-clock-clear267.5.txt) | 263.132589 | 261.970811 |
| [+266.875](../instrumentation/fast-reset/t11-clock-clear266.875.txt) | 261.100141 | 261.453515 |
| [+266.8125](../instrumentation/fast-reset/t11-clock-clear266.8125.txt) | 260.401351 | 261.394797 |
| [+266.75](../instrumentation/fast-reset/t11-clock-clear266.75.txt) | 250.000100 | 261.239213 |
| [+266.625](../instrumentation/fast-reset/t11-clock-clear266.625.txt) | 250.000100 | 261.130183 |

Use the actual per-yaw rows for downstream checks. The maxima alone discard the angle needed to realize the speed.

## Reproduce

Use the [static calculator tables](rail-all.md#reproduce-the-result) and run from the PSS proof project in Ubuntu.

```bash
f=instrumentation/fast-reset
for n in t11-clock-last t11-clock-clear
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
done
(cd build/t11-static && ./t11-clock-last) > build/t11-clock-last.txt
diff -u --strip-trailing-cr "$f/t11-clock-last.txt" build/t11-clock-last.txt
for v in 268.25 267.5 266.875 266.8125 266.75 266.625
do
    (cd build/t11-static && ./t11-clock-clear ../../instrumentation/fast-reset/t11-waiting.csv "$v") > "build/t11-clock-clear$v.txt"
    diff -u --strip-trailing-cr "$f/t11-clock-clear$v.txt" "build/t11-clock-clear$v.txt"
done
```

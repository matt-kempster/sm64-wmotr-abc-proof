# Keeping the ground movement together at quarter 84

**Mario needs at least +268.812896728515625 incoming speed to take the quarter 84 cut** under the [same 1033 assumptions](t11-clock.md). The cheapest working program found so far takes +268.89971923828125. That leaves 0.086822509765625 between them, or 2,845 binary32 speed steps.

The earlier integer yaw calculation let the best speed and the best position for one launch heading come from different ground movements. The [refined calculator](../instrumentation/fast-reset/t11-clock-focus.cpp) checks the same travel inequality inside each ground input box. A box that could still work is split again by incoming speed, normalized stick magnitude or intended turn bin. Speeds and magnitudes can be split down to individual binary32 values. The initial patch remains a position interval throughout. The three supporting quarters and fourth-quarter exit test still grant all floor choices allowed by the interval check.

The calculation starts at +268.80767822265625, the [first speed still open](t11-clock.md#how-close-is-the-quarter-84-result-to-a-minimum) in the earlier test. It checks the still-open positive turn bins 173 to 1533 and magnitudes from zero to one. It stops exploring a box when every incoming speed in it is at least as high as a cheaper unresolved case already found. No monotonicity in incoming speed is needed.

| [Recorded result](../instrumentation/fast-reset/t11-clock-focus.txt) | Value |
|---|---:|
| Last incoming speed excluded | +268.8128662109375 |
| First unresolved incoming speed | +268.812896728515625 |
| Ground stick magnitude | Full |
| Ground turn bin 189 | +3024 to +3039 |
| Launch yaw | −13800 |
| Projected margin | +0.001681005 |

That is the same ground bin and launch yaw as the working program. The extra subdivision raised the lower bound by only 0.005218505859375. The positive margin leaves open whether a single steering history can reach the corner, cross the diagonal, rebound and reach the ground-pound region at the new lower bound. This conditional calculator check does not change the limits for other crossing quarters. It establishes neither a new Rocq theorem nor controller access to 1033.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) and run from the PSS proof directory in Ubuntu.

```bash
f=instrumentation/fast-reset
n=t11-clock-focus
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
(cd build/t11-static && "./$n" ../../instrumentation/fast-reset/t11-waiting.csv) > "build/$n.txt"
diff -u --strip-trailing-cr "$f/$n.txt" "build/$n.txt"
```

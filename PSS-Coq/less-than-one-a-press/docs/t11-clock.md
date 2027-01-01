# The extra quarter works on the east side of the pillar

**+268.89971923828125 before the slide works in the calculator.** Mario takes the small opening beside pillar 1393, rebounds on 1417 on movement 34 quarter one, and keeps sliding for another 16 movements. He enters freefall on movement 51 and reaches BBMaths’s early pickup region after movement 59. This is the requested 133 / 25 / 16 timing.

The earlier [corner comparison](t11-cut.md) explains why arriving at the right coordinates can still fail. The cheaper trip changes the steering before the pillar as well as after it. This is still a **conditional final flight**. No continuous controller history bringing Mario from the PSS window to this small patch, with the required velocity, action and camera, is known.

## What happens on this trip

The [new program](../instrumentation/fast-reset/t11-clock.cpp) uses ground turn +3034, in the +3024 to +3039 bin. It starts at the corner with minimum X and maximum Z on the [1033 patch](t11-lip.md), facing −13863 with stored slide yaw −14480. With the archived camera this means ground stick (−99, −43). No fresh A is needed. The early price is measured **before** the single grounded slide movement.

These are the measurements at +268.899993896484375, nine binary32 speed steps above this program’s first success. The nearest raw stick calculation and relative instructions agree.

| Event | What the calculator sees |
|---|---|
| Ground movement, fourth quarter | Leaves at +269.835388, yaw −13800. |
| Movement 21 ends, air quarter 84 | X −4573.82715, Z −3251.00293. The next quarter gets behind the diagonal. |
| Movements 23 and 29 | Wall 1402 then wall 770 push Mario a combined 101.888188 units, within the 116 allowance. |
| Movement 34, quarter 1 | First rebound on 1417 at X −6476.69092, Y −4145.14111, Z −602.281006. Speed +256.661682. No further wall push. |
| After movement 49 | Gap over the floor 498.721680. Mario can still steer. |
| After movement 50 | Gap 500.108887. Movement 51 starts in freefall above 778. |
| After movement 59 | Y −4407.64111, within the pickup disk for every final full-stick direction. Z can start the ground pound. |

The [controller table](../instrumentation/fast-reset/t11-clock.txt) borrows camera angles only. The last available angle, index 57 in the archived descent, is the one applied to movement 58. Movement 59 has no archived angle. Testing all 4,096 bins covers every possible relative direction for a full stick there. The earlier camera sequence is still a condition. The pickup test checks support, ceilings, stationary rises, disk and interaction timing under [the existing object assumptions](box-star.md).

## How much of that price is exact?

The [frozen sequence scan](../instrumentation/fast-reset/t11-clock-scan.cpp) checks every binary32 speed from the [previous necessary bound](t11-corners.md) through the first success at the specified starting corner. It requires the 1417 rebound on 34.1, freefall on 51 over a live floor, no canceled quarters, no wall push after the rebound and the same early pickup clock. Relative inputs and fixed raw sticks through 58 were checked separately, with all final full-stick directions allowed. Each scan examines 295,195 speeds. Only the last reaches the test on movement 59.

| Incoming speed | Patch points passing | Final full-stick bins for each such point | Largest successful radius |
|---:|---:|---:|---:|
| +268.89971923828125 | 173 / 66,177 | 4,096 / 4,096 | 105.885079 |
| +268.899993896484375 | 726 / 66,177 | 4,096 / 4,096 | 105.880653 |

The first speed is exact **for this fixed sequence at that one starting corner**, with the above conditions. The other 66,176 positions were tested at the two listed speeds. Their lower speeds were not scanned. The [saved scan](../instrumentation/fast-reset/t11-clock-scan.txt) records both interpretations.

## What can be excluded without fixing the sticks?

The [travel calculation](../instrumentation/fast-reset/t11-clock-price.cpp) excludes **incoming speed at or below +268.70 for a corner cut whose preceding quarter is 79 through 84**, subject to the [eastern geometry tests](../instrumentation/fast-reset/t11_east.cpp), the [prior launch range](t11-corners.md) and ordinary uninterrupted motion. It does not cover a later cut, the ordinary exterior path, or a different launch patch. The all-turn minimum is still open.

Let W be westward displacement, the negative of X displacement, and let m be the last quarter on the front side. The cut requires Z below −3251 at m and above −3201 at m+1. The first m quarters must bring Mario most of the way to the corner. The next quarter must cross the diagonal as well as gain 50 in Z. The eastern checker shows that no earlier push can help either west or downhill progress in these cases.

For a launch at (x,z), the required projected distance is at least

```
4588 + x + 0.29 × (−3251 − z) + 15300/266
```

Use coefficients (1, 0.29) through m and (1, 154/266) at m+1. The change of coefficient is justified by the upper limit on Z at m. For the last quarter add 28 times its Z advance above 49.99. Every valid passage has a nonnegative extra term. Including it charges the cost of approaching at a sufficiently downhill angle. A straight-line distance estimate would miss that restriction.

The travel calculator retains all turning choices and their speed costs using the [same velocity interpolation method](t11-late.md). It includes all normalized magnitudes and all still-open ground directions. A coarse envelope covers launches below +269.10. Above it, subdivision keeps position and launch speed tied to the departure yaw bin. Since no wall correction can improve this projection, a calculation dropping those corrections can only help. Each allowed coordinate addition is below 8192 in magnitude. Rounding a velocity product, multiplying by a quarter and adding position costs less than 0.0005 per component per quarter. The 0.082 length allowance covers 85 such steps on both axes and the small extra weight change, with 0.01 extra reserved in the separate 50-unit test. The [least negative score](../instrumentation/fast-reset/t11-clock-price.txt) is −0.2347531 in projected travel units at m = 84.

These are external calculator checks using existing Rocq movement and geometry results. Rocq has not certified the numerical search.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) in Ubuntu. From the PSS proof directory run

```bash
f=instrumentation/fast-reset
for n in t11-clock t11-clock-scan t11-clock-price
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
    (cd build/t11-static && "./$n" ../../instrumentation/fast-reset/t11-waiting.csv) > "build/$n.txt"
    diff -u --strip-trailing-cr "$f/$n.txt" "build/$n.txt"
done
```

# A tighter price for the passage after quarter 84

**The incoming speed for this branch is between +268.83251953125 and +268.840576171875**, a gap of 264 binary32 increments. The lower end comes from the calculator. The upper end is the [shifted program](t11-clock-access.md). This applies to passing behind the east diagonal on air quarter 85, with quarter 84 still in front. A later cut has different constraints.

## Why the speed range shrinks

The [earlier calculation](t11-clock-focus.md) allowed a little slack for rounded wall and speed calculations. Here the price depends on which heading Mario uses in movement 22. The [checker](../instrumentation/fast-reset/t11-clock-tight.cpp) retains every integer yaw in each range, the same 1033 patch, launch conditions and 116-unit wall allowance as the [corner analysis](t11-corners.md). The two extreme heading ranges include some headings that are already too expensive. They are deliberately generous.

| Movement 22 yaw | Weight on the Z crossing | First incoming speed left open |
|---|---:|---:|
| −7728 to −7409 | 31 | +268.838531494140625 |
| −7408 to −7393 | 31 | +268.83251953125 |
| −7392 to −7377 | 25 | +268.83294677734375 |
| −7376 to −3441 | 25 | +268.840484619140625 |

The [output](../instrumentation/fast-reset/t11-clock-tight.txt) identifies the first projection the test cannot exclude. It is at launch yaw −13800, turn bin 189 and full magnitude. The [working flight](t11-clock-access.md) uses the neighboring movement 22 bin beginning at −7392. Passing a travel inequality does not supply a steering sequence.

### Wall coverage

The [east side analysis](t11-east.md) uses the plane expression D = 266(X + 4588) − 154(Z + 3251). A successful cut must have D below −15300. No push before or in this cut helps westward or downhill movement. To sharpen the limit consider the uncorrected quarter 85 point. If its D is between −15367.9 and −15300, its X is in [−4658, −4588] and its Z is in (−3201, −3181]. These bounds follow from the quarter 84 predecessor being east of −4588 and below Z −3251, the less-than-70 quarter movement, and the corner requiring an endpoint above Z −3201. The Y interval [−3252, −3246] covers the launch-height range plus 741 − 18.75 × 85.

In that narrow D strip, the [additional test](../instrumentation/fast-reset/t11-clock-strip.cpp) checks both probe heights and every relevant wall list. It verifies a guaranteed contact with 1390 or 1392, with no other possible wall. If the upper probe does not hit, the lower probe sees the same position. Either contact pushes outward and prevents this endpoint from being behind the diagonal. Thus the uncorrected advance itself must reach D below −15367.9. The [record](../instrumentation/fast-reset/t11-clock-strip.txt) covers this strip in 82,643 subdivision calls.

### Steering and rounding

The [travel projection](t11-clock.md#what-can-be-excluded-without-fixing-the-sticks) now uses 0.293 as its Z coefficient through quarter 84. The final step uses 154/266. Add the nonnegative term from the table for Z travel above 50.00035. A binary32 Z value in this range is spaced by 1/4096. The two strict bounds on opposite sides of −3251 and −3201 therefore require an advance of at least 50 + 2/4096. The final product and position addition together cost at most 1/262144 + 1/8192, leaving more than 50.00035. For the ordinary projection, each component costs at most 1/262144 + 1/4096 per quarter because the whole trajectory here stays within magnitude 8192. The allowance 0.028 covers 84 steps with weights (1, 0.293) and one with (1, 154/266).

Before the cut every facing angle stays negative. If a movement changes the integer yaw by j, truncation toward zero gives a required signed stick contribution between j − 1 and j before rounding. The calculation widens this by 0.002 at each endpoint, covering a rounded angle addition below magnitude 32768 and the stick product. It then tries all 4,096 sine and cosine bins, granting the largest normalized magnitude up to one allowed by that interval. It keeps a zero forward gain available even if no positive one is possible. The gain in speed uses 1.5 times the upper forward component minus 1.349965. The extra 0.000035 covers two binary32 additions below magnitude 512, the small products and the literal 0.35. Subtracting one is exact in this range. The [same interpolation and input subdivision](t11-clock-focus.md) apply to these tighter movement bounds.

These are static calculator results under existing movement assumptions. No new Rocq theorem or controller arrival from the window is claimed.

## Reproduce

Using the [static tables](rail-all.md#reproduce-the-result), run from the PSS proof directory in Ubuntu.

```bash
f=instrumentation/fast-reset
for n in t11-clock-strip t11-clock-tight
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
    args=()
    if [ "$n" = t11-clock-tight ]
    then
        args+=(../../instrumentation/fast-reset/t11-waiting.csv)
    fi
    (cd build/t11-static && "./$n" "${args[@]}") > "build/$n.txt"
    diff -u --strip-trailing-cr "$f/$n.txt" "build/$n.txt"
done
```

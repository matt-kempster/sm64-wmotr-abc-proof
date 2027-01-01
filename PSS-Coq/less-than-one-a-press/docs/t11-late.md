# Why a western flight has to bounce by movement 33

**A slower pickup through the west side of pillar 1393 cannot wait for quarter 133.** This covers every later rebound too, within the [1033 model](t11-corners.md). The current [successful flight](t11-positive.md) lands on quarter 132, the last quarter of air movement 33. That timing remains in play.

Mario needs to get far enough west to clear the pillar. He also needs to travel downhill fast enough to stay above the sloping road. Once he has passed the pillar on the west, he has too little time to do both. Keeping the actual turn cost and the angled wall push together makes the difference.

This is a conditional external calculator exclusion. It uses the [Rocq road constraints](t11-road.md), the ordinary positive-speed slide and one airborne rebound with a live floor at freefall, at most 116 total horizontal wall correction through that rebound and none afterward. It covers attempts to improve on incoming +269.942230224609375 on the small 1033 patch. It assumes continuing air steps have a floor strictly below Mario at the body check before impact, as in [the static flight code](../instrumentation/fast-reset/t11_return.cpp). It does not certify a controller route to that patch or exclude a different approach to the box.

## What a delayed landing needs

Use the [55 linked takeoff envelopes](../instrumentation/fast-reset/t11_q133start.cpp). The earlier bin and speed bounds leave ground bins 173 through 1533, launch speed at least +260.11676 and less than +270.961, launch yaw −13819 through −13440 and height between −2398.22 and −2394.35. Each envelope ties the height on floor 1028 to a range of launch positions, headings and speeds. All stick magnitudes are allowed.

At the body check for movement 34, Mario has fallen 1,734 units. To continue into a first rebound, his support must be below his feet and at most 500 below. The [geometry checker](../instrumentation/fast-reset/t11_lategeo.cpp) enumerates every integer column on every floor in the mesh up to Z −650. Only 1410, 1417 and 1585 can support such a check. At larger Z the required downhill distance is already exceeded. In each envelope the code finds the earliest possible Z column on those three slopes and allows an extra unit for truncation. For the successful finish’s launch height this requires Z above −740. Every envelope needs Z above −790.

The west crossing is the first quarter ending at Z at least −3300, X below −4895. Every quarter travels less than 70 before corrections. Even with 118 units for pushes and rounding there cannot be 34 or fewer quarters left from before that crossing to the required body position. Hence it must occur by quarter 98.

## Checking the walls

The [geometry output](../instrumentation/fast-reset/t11-lategeo.txt) lists all possible contacts in conservative boxes. Quarter 1 begins at takeoff. At movement `i` the speed is enclosed between `260.116 − 2.851i` and `270.961 + 0.151i`, with at most 512 yaw units of change per movement. The early boxes include the remaining distance to a west crossing by quarter 98. Before movement 19 no wall can help. From quarter 73 the boxes include 118 extra units of correction. Before the first westward push, every possible wall changes X eastward or leaves it alone, and can only reduce Z. Thus a crossing without earlier westward help cannot precede quarter 83.

* The first possible westward push comes from 1396 or 1397. Their common face starts at Z −3251. Even reaching X −4836 and Z −3251 takes at least 85 quarters without help. If the incoming probe is still east of X −4895, the upper air probe must also hit 1374. The correction on the front alone costs at least 50. The oblique face at that point is at least as costly. The resulting Z cannot cross −3300. Conversely, if the oblique face acts before the crossing even from the west, it must erase at least 49 of Z. Its Z component is less than half the push. This also covers two hits at the diagonal seam. In either case at most 19 units of correction remain. The raw point needs X no greater than −4875, because a point 20 farther east than −4895 would require more than 116 total. The checker treats this earlier event separately, as mode −2.
* For an ordinary crossing, use the raw west displacement before that quarter’s air corrections. For quarters 87, 88 and 90, split again one quarter later. If Z is below −3251, start the remaining calculation there (mode −1). Otherwise the angled face forces plane distance at least 49.99 (mode 0.498). Its normal is approximately (−0.866836, −0.498594). At the first step onto that face a point west of −4895 cannot be more than 50 inside it. The upper and lower probe coverage is checked along the shared diagonal. Once pushed to 50, motion of at most 70 cannot skip the face on the next quarter. The first two quarters reach at most Z −3160, well before the end of that face.
* For crossings by quarter 89, even the fastest turn toward positive yaw must still be below −7168 for quarters 83–88 or below −6464 for quarter 89. Otherwise the most favorable west movement is too short. For the next nine quarters the displacement increases the distance to the west face by over 0.05 per quarter. At the join of the two angled faces, distance to the rear face is no smaller beyond Z −2985, apart from less than 0.001 of plane mismatch. The rear therefore cannot push Mario forward. By then he has moved over 211 farther west, beyond the reach of that face. The check still leaves four units of positive correction.
* Through quarter 92 the heading is sufficiently negative to keep moving west until movement 33. The rear flat face cannot reach west of −4895. The only walls that can push back east appear from quarter 103 onward near or beyond Z −1778. They are too late to return to the pillar by quarter 106, the last possible contact there. For crossings 90–92, even granting all 116 units on the rear diagonal permits at most 58 in Z. Later crossings get all 116.

## Keeping speed and turning together

The [travel checker](../instrumentation/fast-reset/t11_late.cpp) works backward over 33 movements. It maximizes weighted displacement. Each weight charges the west and downhill movement needed at the crossing, plus the downhill movement still required after the previous quarter. A candidate meeting all requirements would give a nonnegative score.

For mode 0.498 it adds 0.498 times the surplus over the required plane distance. The west weight left on the original crossing remains nonnegative. The angled wall’s correction cannot improve this combined score because each unit of correction loses more than 0.498 in Z. Earlier front-wall losses never improve the pre-crossing score. The test allows twice the largest coefficient norm for accumulated position rounding, using the [contact count bound](t11-road.md).

A heading bin contains 16 yaws. Let `r` be the low four bits. The checker tracks speed plus `rate(i) × r` at movement `i`. For each bin change it tries all residual differences from −15 through +15. A yaw change of magnitude `d` requires a sideways stick fraction of at least `max(0,d−1.003)/512`. The remaining forward component is bounded by the unit disk, enlarged for table rounding. This gives a bound on the gain in the adjusted speed, including both endpoint residuals. It avoids spending the same 15 low yaw units afresh on every movement.

For any fixed continuation the resulting projected travel is affine in this enlarged speed. The maximum over continuations is convex, so the chord between two speed samples bounds the whole interval from above. Negative projection coefficients are replaced by zero before pricing the speed gain. The two-unit spacing is an interpolation grid for upper bounds, not a restriction to speeds on that grid.

All 35 checks in the [saved output](../instrumentation/fast-reset/t11-late.txt) end with negative scores. The closest is **−10.867814** at crossing quarter 88, even after corrections and rounding. This is a weighted displacement margin, not 10.87 units of missing speed. The test never needs to assume what the player does after the rebound.

## Reproduce

Use Ubuntu with the [static tables](rail-all.md#reproduce-the-result) in place. From the PSS proof directory run

```bash
f=instrumentation/fast-reset
for name in t11_lategeo t11_late
do
    g++ -std=c++17 -O2 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
./t11_lategeo > ../t11-lategeo.txt
./t11_late ../../instrumentation/fast-reset/t11-waiting.csv > ../t11-late.txt
for name in lategeo late
do
    diff -u --strip-trailing-cr "../../instrumentation/fast-reset/t11-$name.txt" "../t11-$name.txt"
done
```

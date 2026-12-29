# Could Mario leave the road earlier on the 8.097-unit line?

**An ordinary jump kick or a fresh airborne butt slide from the final decline runs out of height before Mario can use Z near the box.** This is the case even if we let him launch from any point on those road triangles. The calculator also checks the earlier supports on this branch, back to the [landing on 1033](near-pound.md).

I used the [low ground-pound target suggested by BBMaths](../../docs/box-star.md). To give Mario extra room, I ignored X entirely and accepted any position at Y ≥ −4424 and Z > 5653. He can change horizontal direction freely in the calculation. I granted access to launches without proving those actions possible. This is a conditional static calculation, with no new emulator test.

## The airborne action matters

In `act_butt_slide_air`, Z alone does not request a ground pound. A fresh airborne slide must first pass the timer and clearance checks to switch to freefall. The timer needs **30 completed updates**. I allowed the switch from then on regardless of clearance. A jump kick gets a separate, even more generous test that allows a ground pound at any time.

Starting with zero vertical speed, even the best one-bounce timing in this calculation has lost 255 units of height by the time the timer can help. That includes up to 79 units of upward correction at the bounce. With one unit of additional position rounding, **a start below −4170 is too low**. On the recorded slide the last sample above this cutoff is 3911 at Y −4161.113. On 3912 Mario is already at −4170.469 on 1410. He reaches the platform on 3971.

Here's how I checked it. Give Mario a rebound on airborne update *i*, ignore the descent during the partial update where it happens, and add up to 79 in height. Before the bounce the successive vertical velocities are 0, −4, −8 and so on, stopping at −75. After it, start at the lesser of 2*i* and 37.5 and again lose four per update to −75. The best timing after at least 30 updates is *i* = 15 followed by 15 more. The first 14 updates lose 364. The upward correction gets 79 back, and the 15 after the bounce add 30. The net change is −255. A bounce that late needs a real floor at the right height, which I have not required here.

## Can a wall make up the missing distance?

Wall pushes can move Mario farther down the course than his speed alone would suggest. For this test I used a coordinate that **gives him the whole entrance for free**. It ignores distance before Z −1300, between Z 4000 and 4700, and beyond 5900.

```
f(z) = clamp(z, −1300, 5900) − clamp(z − 4000, 0, 700)
```

This coordinate only increases when Z increases and never faster than Z. The [calculator](near_bounce.cpp) checks that no static wall query at Y ≤ −2000 with radius at most 50 can increase it. It covers all 126 positive-Z wall triangles that could extend down this far. The map is divided into 64 × 32 cells. In each cell every triangle that might hit gets its full two radii of displacement along its normal, rounded upward. The game tests each triangle at the original coordinates of the query. We can therefore sum all of these allowances, even when several hits would be mutually exclusive. Negative-Z pushes only reduce the result.

All 3,205 cells with a possible positive push, including their maximum displacements, stay within **Z ≤ −1398**, **4032…4674** or **Z ≥ 6016**. Repeated contacts stay covered because each separate query obeys the same bound. The highest source vertex among the 51 supports is −2267. Even adding 112 height, two units of error and the upper wall probe at +150 gives −2003. The one-bounce model gains at most 83 before rounding at any point.

## The last road

From sample 3898 through 3956 Mario uses 1410, 1417, 1585, 1658, 782, 778 and 777. The result also covers their neighbor 1659. Everywhere on those triangles, **10Y + f(Z) ≤ −41640**. This comes from checking the vertices with the larger, convex expression 10Y + max(Z, −1300). The target needs more than −39287. Giving Mario 34 in Z on his departure quarter including truncation, one unit of support height error and one of in-flight rounding leaves **2299** to gain in that weighted coordinate.

| Flight | Maximum gain in 10Y + f(Z) | Still short by more than |
|---|---:|---:|
| Direct drop, vertical speed 0 | 240 | 2059 |
| Jump kick, vertical speed +20 | 1440 | 859 |
| Any direct launch up to +28 vertical speed | 2200 | 99 |
| Fresh slide, one optional bounce, grant Z immediately | 2030 | 269 |
| Same slide, wait at least 30 completed updates | 1050 | 1249 |

These figures give Mario 120 units of positive Z movement per update, in addition to any qualifying wall pushes. The largest speed magnitude in the 216 recorded grounded rows through 3956 is 102.355. Raising the allowance to **160 per air update** while keeping the same 34 departure allowance still leaves the timed slide short by more than 49. These are deficits in the weighted coordinate. At the minimum required height they measure missing Z after the coordinate change.

## From 1033 through the earlier bend

The [joint study](../../docs/near-finish.md) distinguishes the best vertex from Mario’s actual height. On sample 3831 the flight allowance falls to 48 updates and the speed requirement rises to more than +123.814. The calculator prints the 44 integer pairs in the Rocq check. It rounds the initial allowance up to a whole unit, uses a generous duration of floor((2Y + 13919) / 150) at the highest vertex, then rounds the mean allowance up again after adding 2 + 0.08 × (duration + 1).

There are 44 more grounded supports in the recorded branch. The start on each can be as high as its highest vertex and every one lies before Z −1300. Even granting vertical launch speed +28, without a rebound the flight can last at most 47 updates at the target height. At 120 Z per update that leaves a deficit of more than 579. A jump kick at +20 lasts at most 44, leaving more than 939.

For the longer flights with a possible bounce, I used the fastest recorded speed magnitude on each triangle plus an allowance of 11 for the departure. The air envelope starts at least at 40 and grows by 0.153 per update, with another two units of displacement per update for ten units of perpendicular steering and rounding. These speed assumptions matter. A fresh charge or larger stored velocity on the same floor can escape this test. Even with the timer ignored the smallest gap is **277.35** on 1446, allowing 50 airborne updates. The recorded speed there is +101.931473 and the generous departure allowance gives +112.931473. The calculated requirement on that floor is above +118.4785 within this model.

## Limits and reproduction

The test covers a single uninterrupted flight from the given supports, with normal gravity, no upward impulse beyond the stated launch and at most one rebound. It assumes no canceled vertical quarter, additional support, moving object, action that interrupts gravity or extra position correction beyond the bounds. It allows wall pushes, but a new movement action with different physics needs its own test. It does not cover a new launch from a different surface or the finish steps themselves.

The time calculation checks through 200 updates. In the weighted bounds it suffices to consider 0…30 updates on either side of the bounce. Beyond 30 the extra movement has reached terminal descent and the bounce speed is already capped. Removing such a movement increases the height bound by 75 and sacrifices at most the stated horizontal allowance. For the unweighted time cutoffs, after 200 total updates at least one side must already have 100. Removing a terminal step from that side can only improve the height bound, so later arrivals cannot repair a miss at 200.

In Ubuntu-24.04, from the PSS proof directory with the existing PSS surface table and `near-pound/held.csv`, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -I../../../reference-sm64-decomp/include instrumentation/fast-reset/near_bounce.cpp -o build/near_bounce
(cd ../../../build/pss-tyler/corner-study && "$p/build/near_bounce")
```

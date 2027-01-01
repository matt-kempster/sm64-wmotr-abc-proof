# Incoming speed on 1033 with all ground turns

**[Current results](t11-routes.md)** The [new +2776 route](t11-positive.md) and the [last crossing at the bend](t11-corners.md) narrow both ends of the interval below.

**+256.3089599609375 to +269.956878662109375** was the interval left for the slowest finish from at least one point of the [small 1033 patch](t11-bend.md). The lower number is a necessary condition. The upper number works in the static calculator, including the full pickup test. The difference is about 13.648 speed. The exact minimum with unrestricted ground turns is still open.

Measure speed *before* the first uncapped grounded butt-slide movement, with velocity along facing −13863. Keep the [ordinary fourth-quarter takeoff, one rebound and low pickup](t11-lip.md). Sum the lengths of every horizontal wall correction through the rebound and allow up to 116 units. Require zero correction later. Require a live floor beneath Mario when he enters freefall. Earlier launches, other actions, a second rebound and a later pickup are outside this calculation. No controller route into the patch is assumed.

## Why the rebound height matters

When the floor catches Mario below its surface, the game raises him to that surface. A loose allowance of 80 units could make a late landing look possible. In this channel Mario can fall just 18.75 units per quarter. If he was above the road one quarter earlier, the floor can only return that fall plus the amount the road itself rose. Usually the road is sloping *away* from Mario.

The [snap calculator](../instrumentation/fast-reset/t11_snap.cpp) checks how much lift this allows for rebounds on air quarters 129 through 156. The first two possible quarters, 127 and 128, instead use a 31.1 allowance because even the highest part of the target plane is at Y −4034 and the pre-impact height is at least −4065.

1. At the start of the impact movement the height is between −4515 and −4044. The timer would switch Mario into freefall over a drop exceeding 500, ending this rebound possibility. Take the 1410, 1417 and 1585 footprint, expand by four quarters of motion and all 116 units of correction, and check the live floor columns in that area. Only X columns −6869 through −5845 at Z column −1672 or higher survive.
2. The previous body probes had to be within 117 units of that live position. In this area the most positive wall Z normal is below 0.028. Even 116 units of correction can push Mario less than four units toward positive Z. This puts both probes at Z above −1678, where only the two straight walls can push him. They have no Z component.
3. When rebound Z ≤ 0, traveling to Z > 5653 in at most 26 movements requires positive Z velocity at the rebound. Even allowing +283 speed, 33 yaw bins of steering and 10.01 units of lateral travel per movement, the cosine of the rebound heading must exceed 0.22. That heading and velocity hold throughout the impact movement, so each quarter stays in this straight section. For a rebound beyond Z zero, even spending the entire movement and correction allowance backward cannot put the earlier probes near Z −1678.
4. The two body probes leave Mario at least 24 units inside the walls. Each air quarter moves less than 71 horizontally, so it cannot carry him over 47 units outside. The two radius-50 air probes bring him back inside. The calculator checks both pairs against each possible wall list in 347,143 column and height boxes. A rounded diagonal missed on one triangle is allowed when the other probe is certain to catch him. The road rises by less than 6.8 in any 71 columns. Starting above that road puts Mario less than 26 below it next quarter. The floor selection check includes that full 26-unit depth, so he either lands or stays above the road. Repeat through the impact quarter.
5. Together this gives **at most 25.55** of lift. At Z ≤ −700 the return demands enough positive Z movement to cross at least 23 integer columns during the last quarter. This cuts the lift to **16.578**. The [saved bounds](../instrumentation/fast-reset/t11-snap.txt) cover the other target bands. Cosines there are rounded for display. The displacement tests use the actual table values.

## What the lower bound checks

[RailRoad](../proofs/RailRoad.v) connects the timer and road geometry for the JP and US meshes. After 30 completed movements, the next body-corrected floor query must be at X ≤ −5685 for Mario to keep steering. The corresponding limits after 31 and 32 are −5822 and −5845, if he is still approaching the rebound. The theorem also constrains how much downhill travel is needed between the rebound and the freefall trigger. The selected audit of RailRoad and RailLip passed with 247 of 247 modules integrated. The numerical checks below run separately.

The [air calculator](../instrumentation/fast-reset/t11_road.cpp) keeps 115 possible triples of impact quarter, remaining movements and steering duration before freefall. It prices the two earlier X constraints, the [pillar split](t11-pillar.md), the rebound position and the travel to the pickup together. It permits every yaw bin and accounts for the speed paid to enter it. For each pair of adjacent bins, it allows every change in the low four bits of the angle. Adding the small residual-angle charge over the flight leaves a boundary term of at most 15 times the initial weight. The calculation deducts this term. It also grants the full 116 units of early correction and two units for rounding. The contact-count check in the snap calculator bounds the latter at 1.69, including the coordinate additions.

The weakest surviving requirement is for quarter 133, 25 subsequent movements and 16 of them before freefall. This combination needs a launch speed of at least +256.19863. It does **not** demonstrate that the landing or the corresponding flight occurs. The [turn and takeoff calculator](../instrumentation/fast-reset/t11_trade.cpp) couples this requirement to the ground loss and finds that the first incoming speed left open is +256.3089599609375. An optional 120-step search for better weights gave the same overall bound. See the [115 rows](../instrumentation/fast-reset/t11-road.txt) for the untuned check.

## A second crossing test

The [passage calculation](../instrumentation/fast-reset/t11_tunnel.cpp) checks the first air quarter ending at Z ≥ −1824, if it occurs by quarter 128. At that crossing, **X must be below −5845 or above −5026**. This covers the front of the passage only. It leaves the east side open and is independent of the speed bound above.

An endpoint inside the forbidden strip is too distant before quarter 92. From quarter 92 through 128 its pre-impact Y is in [−4065, −3350]. The two body probes, if present, and the air probes must fit within one quarter of motion and 116 units of wall correction of that strip. No wall there can supply four units of positive Z correction under that budget. Before the air probes the only positions that could reach the strip have X in [−5962, −4909] and Z in [−1828, −1749]. A mandatory contact with 768 or 769 forces Z back to −1828 before accounting for positive corrections. Testing both probes and subdividing uncertain boxes closed all 157 checks. The positive-Z wall allowance matters here because the front and oblique walls can act together.

## Reproduce

From the PSS project directory, use the [static tables](rail-all.md#reproduce-the-result) and run

```bash
f=instrumentation/fast-reset
for name in t11_snap t11_road t11_tunnel
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
./t11_snap > ../t11-snap.txt
./t11_tunnel
./t11_road ../../instrumentation/fast-reset/t11-waiting.csv 0 > ../t11-road.txt
for f in t11-road.txt t11-snap.txt
do
    diff -u --strip-trailing-cr "../../instrumentation/fast-reset/$f" "../$f"
done
```

Use 120 in place of 0 to repeat the optional weight search. This changes individual timing bounds. Its extra diagnostic lines may be printed in a different order.

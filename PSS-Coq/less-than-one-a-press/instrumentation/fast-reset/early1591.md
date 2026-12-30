# What happens immediately after 1591?

**[Follow-up with the bidirectional calculator](../../docs/flight1591.md)** The position ranges separate even when we allow continuous steering in the ordinary flight model. The sampled trials below illustrate how Mario can make the turn and still miss.

**Mario can clear 1591 and still make the turn. Every tested freefall that kept the target speed and facing to the right height overshot the corner.** This is a forward calculator search from one supplied rebound in the [fourteen-floor study](../../docs/rebound14.md). It does not establish a controller route or exclude all steering sequences.

## Clearing the first wall

The supplied state has X 5231.28564, Y −222.570633, Z 5069.52881, speed +308.23938, yaw +29869, upward speed +2, timer 1 and a spent bounce. On the next airborne butt-slide movement the calculator tried all 4,096 full-strength trigonometric table entries relative to Mario's facing. Offsets +2368 through +30736 in steps of 16 keep him airborne. The other 2,322 choices put him back on the ground. This covers the ideal table entries for this one movement. Actual camera-relative stick choices and partial magnitudes are separate questions.

Subsequent wall contacts narrow the options. On the 33-choice search, 1,593 of the 1,716 attempted movements at timer 6 hit a wall too directly. By timer 9 the surviving branches that still passed the speed and turn screen were at X 4845.9…4897.1 and Z 3007.2…3015.2. These are observed ranges after pruning.

## The timing problem

Counting the bounce as movement one, the [freefall target](pin_feed_inverse.md) needs a landing on movement 35, quarter two. This is movement 34 after the bounce. The neighboring quarters give unsnapped Y −1936.32 and −1973.82, outside the accepted range −1965…−1940. Quarter two gives −1955.07. On the finest search one branch passed 95.12 horizontal units from (1500, −2776) at timer 32. Mario was still at Y −1767.57 with the slide timer running. The close pass and the best later approach came from different input histories.

| Full-strength choices per movement | Freefall samples passing the final speed, yaw and sideways checks | Furthest positive Z among those samples | Nearest to (1500, −2776) | Landings there |
|---:|---:|---:|---:|---:|
| 33 | 116 | −3087.1 | 571.08 | 0 |
| 65 | 282 | −3083.7 | 580.20 | 0 |
| 257 | 864 | −3084.2 | 572.84 | 0 |

Even the largest Z was about 296 units beyond the nearer edge at −2788. No qualifying sample touched any floor on that quarter. Counts are attempts before merging equivalent search cells. The three searches can overlap.

The [program](early1591.cpp) tests relative offsets from −16384 to +16384. It uses the existing airborne slide calculator until the gap forces freefall, then keeps facing fixed and allows sideways control. It rejects premature landings, ceiling conflicts and head-on walls. It ranks candidates by remaining speed after turning, retaining one representative per 22 × 22 horizontal cell, 96 yaw units and action, capped at 12,000 per movement. At the target quarter it requires freefall, speed +288.390625…+291.5, yaw −23600…−23505 and sideways velocity +9.5…+10. The intended landing is on 1541 at X 1489…1512, Z −2788…−2765. Pruning can lose useful trajectories, and the search omits the backward stick hemisphere, smaller stick magnitudes and other actions.

## Reproduce locally

Run from PSS-Coq/less-than-one-a-press with the existing local surfaces export and decomp headers.

```sh
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/early1591.cpp -o build/early1591
calculator="$PWD/build/early1591"
cd ../../../build/pss-tyler/corner-study
for step in 1024 512 128
do
    "$calculator" "$step"
done
```

# Reopening the 1033 approaches at lower speed

**[Later calculation](t11-further.md)** Two earlier rebounds on 1410 and 1417 lower the incoming speed to +275 and +271.25 respectively.

**The cheapest new example arrives at +284.** It passes the static finish checks on the same small [1033 patch](t11-middle.md) at yaw −13863. We still need a controller history to deliver that landing. The first takeoff screen is complete. The new flight and impact checks from those takeoffs are unfinished.

## A slower finish

Keep the relative ground direction +2816, incoming horizontal velocity along facing and the first grounded slide still available. Using the earlier template, change air movements 1–2, 19–27 and 28 through the rebound. After the bounce allow the full half-turn range, including the faster forward component, through the first freefall movement. Then steer backward through 58.

| Incoming | First change | Bend change | Late change | After bounce | Rebound on 1585 | Freefall |
| ---: | ---: | ---: | ---: | ---: | --- | ---: |
| +289 | −1696 | +1024 | −4000 | 23040 | 34 q3 | 49 |
| +286 | −3040 | +1024 | +5216 | 6272 | 34 q2 | 48 |
| +285 | −2080 | 0 | +4192 | 7040 | 34 q2 | 48 |
| +284 | −2272 | +2048 | −2976 | 8832 | 34 q2 | 48 |

The +284 center line bounces at (−6577.619, −4166.123, −380.497). It reaches (−6315.367, −4370.123, 5849.876) before Z. That's only **0.123** below the top of the low attack window and about **2.856** inside the far Z boundary. The whole small landing patch passes at this speed with both ideal directions and the recorded-camera stick projection. As before, we assume that camera history and the early box interaction clock. No emulator or prepared state was used.

[The grid](../instrumentation/fast-reset/t11_cheaper.cpp) checks integer speeds 289 down to 250 and stops at the first match at each speed. It keeps a rebound on movement 34 on 1585 and 24 later movements. No match at +287, +288 or below +284 in this grid gives no exclusion between or outside the examples. **+290 is not a minimum in this model. The unrestricted minimum remains unknown.** [Output](../instrumentation/fast-reset/reopen-below290.txt)

## Reusable first takeoffs

We kept the [original 105 group identities](rail-all.md) and redid the first grounded update using the archived projections. For each position bin, bound both velocity components. Keep the same velocity box through the ground quarters, allowing each selected slope and the two wall checks. Recheck each possible drop at the integer floor columns. The takeoff can occur on any of the four quarters. There is no required final speed in [this pass](../instrumentation/fast-reset/t11_starts.cpp).

| Set | Groups | Projected entries | Groups with a possible drop | Entries in surviving bins |
| --- | ---: | ---: | ---: | ---: |
| [Original, 4-unit position bins, 2-unit velocity bins](../instrumentation/fast-reset/reopen-first105.txt) | 105 | 193,596 | 28 | 45,670 |
| [Same starts, 1-unit position and velocity bins](../instrumentation/fast-reset/reopen-fine105.txt) | 105 | 193,596 | 27 | 44,657 |
| [Additional starts, coarser bins](../instrumentation/fast-reset/reopen-extra105.txt) | 1,884 | 722,169 | 544 | 227,458 |

The fine pass retains groups **0–3, 6, 15–24, 33–35, 37, 50, 53, 90–91 and 101–104**. Group 49 drops out on refinement. The 78 others in the original census fail this necessary takeoff check under the projection assumptions. A bin can include entries with no valid departure. The 27 groups have 253 stored tile boxes counting each group separately.

For the additional starts, [the census](../instrumentation/fast-reset/rail_all.cpp) removes the +269 input cutoff and the +300.500 destination budget. Of 27,125,855 projections from 402,571 records, 11,808,837 have positive speed and 6,208,081 also clear the initial height filter. The preliminary drop test retains 804,118 distinct endpoints representing 915,765 projections, including all 152,256 distinct endpoints in the original groups. The additional groups have separate IDs from 105 through 1988. They can overlap the original geometry.

The projection period through sample 3795, original stop when prior magnitude falls below 240, height cutoffs −3170 and −2930, static supports, one or two ordinary airborne slides up to 30 movements each and the other [model limits](rail-drop.md#scope-and-reproduction) remain. The result allows an initial action change without demonstrating how the player obtains it.

## What Rocq established

[RailAll.direct and RailAll.relaunch](../proofs/RailAll.v) accept a variable arrival requirement and retain the air turn penalty. Even with no steering cost, 30 ordinary air movements can add at most 4.591. Two legs with at most 60 combined movements and an intermediate gain of at most 10.500 can add at most 19.681. Subtract these allowances from the required arrival to obtain necessary first launch speeds.

| Required arrival | One flight | Two flights |
| ---: | ---: | ---: |
| +290 | +285.409 | +270.319 |
| +284 | +279.409 | +264.319 |
| +280 | +275.409 | +260.319 |
| +270 | +265.409 | +250.319 |

The selected audit passed on Coq 8.16.1 and CompCert 3.15 with 245 of 245 modules linked. Each selected theorem has four allowed foundations. The proof covers these conditional speed implications. The cuboid calculation remains separate.

## Where the search stopped

The [five earlier timings](t11-middle.md) still fail at 1042 under their stated assumptions. We have **not** applied that airborne interruption test across the new set. The next calculation needs to allow both direct landings and rebounds on either leg, retain remote support and use the new speed goal throughout the intermediate slide. A wall hit in an earlier quarter can be replaced by a landing in the same update. Keep those branches until the update ends. No full controller run or global impossibility follows from these checks.

## Reproduce

Use the [existing archive and static tables](rail-all.md#reproduce-the-result) with the original `build/all-departures.csv`. Use fresh output paths. Run the following from the PSS proof directory in Ubuntu.

```bash
f=instrumentation/fast-reset
for name in rail_all t11_starts t11_cheaper
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
(
    cd build/t11-static
    a=../../../../../build/pss-tyler/corner-study
    ./rail_all "$a" ../unpriced.csv unpriced
    ./t11_starts ../all-departures.csv "$a" ../first105.txt 0 105 4 2
    ./t11_starts ../all-departures.csv "$a" ../fine105.txt 0 105 1 1
    ./t11_starts ../all-departures.csv "$a" ../extra105.txt 105 10000 4 2 ../unpriced.csv
    ./t11_cheaper ../../instrumentation/fast-reset/t11-waiting.csv
)
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.RailAll rail_all_checked PSS.Proofs.RailImpact rail_impact_checked
```

Each `g` line gives group, floor, initial yaw bounds, speed ceiling in thousandths, projection count, distinct count, surviving bin population, quarter mask (bits 0 through 3), remaining yaw bounds, remaining ceiling and tile count. Ignore empty yaw bounds if tile count is zero. Each `c` line gives the tile key followed by low and high X, Y and Z. The local audit is in `build/audit/20270101-114823-6d8_cjiw`.

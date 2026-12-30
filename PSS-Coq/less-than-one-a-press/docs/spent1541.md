# An earlier bounce on 1601 leads to the box star

**The JP replay collects the box star with inherited A after one supplied start.** At sample 3584 of Kieran’s opening, the test places Mario just after a first rebound on floor 1601. Everything after that change uses [215 fixed controller inputs](../instrumentation/fast-reset/spent1541_jp.csv). Reaching the rebound from ordinary entry is unresolved. All four possible contact quarters of this example fail the ordinary takeoff test.

[41 rebound cuboids and entry results](rebound19.md) · [Rebound lookup](https://pss-route-wiki.tra38.chatgpt.site/#spot/spent1541) · [Exact setup and replay](../instrumentation/fast-reset/spent1541_jp.md) · [Calculator](../instrumentation/fast-reset/spent1541.md) · [Rocq](../proofs/Spent1541.v) · [Box-star cuboid](box-star.md)

## Two cuboids with different jobs

BBMaths suggested enclosing the region where a low ground pound can break the box and get its star. Inside that **inner** cuboid, the geometry works given the action, clearance and timing assumptions. Missing the cuboid can still work. Outside its corners the rounded horizontal distance may still be below 117.

For an earlier rebound we need **outer** cuboids. Each gives necessary coordinates for a particular destination, floor and time. A point inside can still fail. Mario must actually touch the triangle there, with the right velocity and enough time to finish. A single large envelope would combine incompatible heights and times. The [692-row table](../instrumentation/fast-reset/spent1541.csv) keeps three overlapping searches separate.

| Landing on 1541 | Floor and timing cuboids | Distinct floors | Latest allowed by calculator |
|---|---:|---:|---|
| X 1494, Z −2786, +291.265625, yaw −23216 | 147 | 13 | 34 q2 |
| X 1505.000488, Z −2785.999512, +290.949982, yaw −23584 | 209 | 24 | 34 q2 |
| X 1489–1512, Z −2788 to −2765, +288.390625 to +292, yaw −23632 to −23201 | 336 | 30 | 34 q3 |

The first target originally gave geometric overlap on the way to the box. The second reproduced the [three-movement JP relaunch](direct1597.md) without insisting on its earlier pose. The last includes nearby landings, including the new successful replay. Do not add their counts to estimate odds. The [separate exact pose check](../instrumentation/fast-reset/spentExact.md) eliminated 19 height matches for the six fixed pre-31 states in its ordinary wall-free model.

## What worked

Filter the first target to floor 1601, rebound on air movement 2, then 31 full movements and quarter 2 of the next movement. This gives X 4502–4701, Y −416.511 to −398.849, Z 5913–6118 rounded outward. The calculator found 20,487 matching integer X/Z floor queries in that row. It suggested this specific post-rebound state.

| X | Y | Z | Forward speed | Facing and stored slide yaw | Vertical speed |
|---:|---:|---:|---:|---:|---:|
| 4573.795898 | −403.501831 | 5935.430664 | +305.363312 | +32573 | +4 |

Mario is in airborne butt slide with timer 2 and the first bounce spent. The actual sticks land at X 1494.015991, Z −2785.979004, speed +291.264740, facing −23215. On the next movement Mario leaves 1541 at +291.579803 with a fresh timer. He bounces on 1585 and enters freefall just after clearing the 500-unit test by 0.796. One ground pound gets the star.

With the relaunch counted as zero, Mario’s feet at +65 are at (−6400.984375, −4417.564453125, 5770.740234375). That puts them **6.435546875 above the lower face of BBMaths’s cuboid**. Z is pressed at +66. The box starts breaking at +70, the star appears at +79 and Mario collects it at +182. JP Mupen64Plus and Wafel agree on ten fields across 215 updates. Wafel checks the identity of the spawned star and Mario’s grab.

## What the timing rules out

Let the first rebound happen on air movement j. It ends that movement, even on an early contact. Let k count actual later quarter-steps through the landing. The landing time on the game clock is 4j + k. The upward speed immediately after the bounce is the smaller of 2j and 37.5 for the ordinary zero-lift start. Each following movement subtracts 4 down to −75. In eighths of a unit the vertical displacement on post-bounce quarter i, starting at zero, is the larger of −150 and min(4j, 75) − 8 floor(i/4).

[Spent1541.v](../proofs/Spent1541.v) checks this rule against the binary32 gravity and bounce operations. It bounds the accumulated rounding error and uses the two road planes and the last horizontal quarter to place Mario above −1939 just before crossing and below −1940 on the unsnapped crossing. Subtracting the vertical travel gives the permitted rebound height. The X and Z bounds subtract the ranges of summed quarter velocities and corrections from the destination rectangle, allowing rounding. These are conditional bounds. The turn ranges, reverse wall checks, floor enumeration, timer clearance and the numerical CSV come from the calculator.

* At least 21 quarters must follow the rebound for the ordinary downward crossing. The generated support and travel checks in PinFeed allow only 17 in the tight final heading range from a live floor. A turn or correction earlier in the flight is essential.
* Crossing by quarter 135 would require an initial takeoff **below Y −263**. With takeoff between −220 and −205, including the [six direct 1597 launches](direct1597.md), Rocq gives **quarter 138 or later**. The broad inverse calculation ends at quarter 135. Under their shared hypotheses, no one-bounce version of those six launches reaches this landing. This comparison combines a theorem and a calculator result.
* The audit passed for `PSS.Proofs.MainTheorem.pss_speed_boundary` and `PSS.Proofs.Spent1541.spent1541_checked` with 152 of 152 modules linked and only the six allowed foundations. The proof assumes ordinary gravity, one rebound, a snap that does not lower Mario, no intervening vertical correction or lost quarters after the rebound, and a final crossing from above over the stated road. It does not prove all possible game executions.

## Where the route still breaks

In the two-direction stick search, 243 supplied rebounds matched the ideal X 1494 landing and 938 matched the X 1505 landing. For the former, 190 passed the earlier drop test and 18 also had a possible nearby support. All 18 failed the direction check. The corresponding counts for X 1505 were 795 and 189, again with zero survivors. The earlier check allows up to 45° between travel and facing on the last ground departure under the [stated assumptions](../instrumentation/fast-reset/spent1541.md). For the new JP example alone even the drop fails. A first bounce reached in a different way or a nearby landing can matter.

## Which 18 rebounds passed the support test?

**All 18 are on floor 1606.** These are 18 different positions and velocities just after the first bounce. All reach the same aimed landing on floor 1541 in the calculator. The [full list](../instrumentation/fast-reset/spent1541-1606.csv) keeps the original search order. Row numbers below start at 1 after the header. The quarters describe when the first rebound could have occurred under the drop and support tests.

| Air update | Possible quarters | Count | Rows |
|---|---|---:|---|
| 2 | 4 | 3 | 6, 7, 18 |
| 3 | 1 | 14 | 1–5, 8–14, 16–17 |
| 3 | 1 or 2 | 1 | 15 |

The [JP pickup on 1601](../instrumentation/fast-reset/spent1541_jp.md) is a separate example in the original 243. It failed the drop test on all four quarters. Even the closest of these 18 positions is 376.599 horizontal units away from that rebound. Their speeds run from +357.241791 to +360.224365, compared with +305.363312 on 1601.

On 1606 the earlier launch would have to move toward increasing Z. Even after allowing 513 yaw units of turning per air update, the smallest difference between facing and travel that permits **any** positive Z velocity ranges from 11,030 to 12,671 yaw units (60.59°–69.60°). The original check allowed 8,192 (45°). This is a necessary direction test in the calculator. It leaves distance, wall response and getting into the action unresolved.

**[Follow-up on all 41 rebound boxes](rebound19.md).** Even free choice of the final grounded travel angle leaves no ordinary launch into these regions. The 18 on 1606 passed a loose 130-unit support test. Rocq bounds the last attempted ground quarter by 94 units per axis at the requisite speeds. The new check handles wall corrections separately and puts every candidate support for a death-plane launch outside the static mesh. The inverse flight and wall enclosures remain calculator inputs. This supersedes the earlier suggestion to pursue a larger turn on rows 10 and 15.

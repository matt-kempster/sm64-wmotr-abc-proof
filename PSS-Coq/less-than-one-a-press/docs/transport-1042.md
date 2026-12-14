# Carrying speed to 1042

The prepared [late turn](../instrumentation/late-1042/README.md) before 1042 needs +336.896027 at (1590.641, −5485.003) in X/Z. The turn leaves Mario at (1325.459, −5295.612) and −335.896027. **Even the exit requires more speed than the conventional uphill corridor allows under the conditions below.** This leaves other entries into the 1042 plane open.

## What Rocq checks

[Transport1042.v](../proofs/Transport1042.v) reads the two generated PSS maps. It checks the mouth at Z = 4067, the vertices of 1042 and nine cuts across the road. Each cut considers upward-facing triangles spanning the cut whose Y extent intersects the given height band. For each candidate triangle an integer calculation finds a separating line. A real-arithmetic proof shows that every point of the projected triangle on that cut obeys its bound, using nonnegative vertex weights summing to one.

| Cut | Height band | Necessary coordinate |
| --- | --- | --- |
| Z = −1778 | −4500 to −3500 | X ≤ −5740 |
| Z = −2610 | −4500 to −3500 | X ≤ −5716 |
| Z = −3173 | −4500 to −3500 | X ≤ −5548 |
| X = −5267 | −4100 to −3200 | Z ≤ −3493 |
| X = −4716 | −4000 to −3200 | Z ≤ −3712 |
| X = −2003 | −3440 to −2800 | Z ≥ −4217 |
| X = −31 | −3200 to −2100 | Z ≤ −5634 |
| X = 308 | −3200 to −2100 | Z ≤ −5717 |
| X = 620 | −3200 to −2100 | Z ≤ −5702 |

The route condition is that the horizontal path from the chute mouth crosses these projected sections in order. The sum of straight distances between crossing points must fit within the available travel. Projecting the ten segments onto directions of length at most one gives a lower bound of **14132 + 0.97609 × (X − 620) + 0.21735 × (Z + 5702)** to a final (X, Z). This strengthens the [preliminary four-cut estimate](../instrumentation/late-1042/search/README.md).

Both generated deceleration routines contain the call moving signed speed toward zero by one. The transport proof assumes each later movement loses at least one magnitude unit, counts the entire update crossing the mouth and allows any heading. Excess travel is the sum of nonnegative allowances for individual movements beyond their speed magnitudes. A shorter movement does not cancel an earlier overrun. These allowances can cover wall movement or rounding gains. The proof gives the following implications for the [conditional rear-turn estimate](../instrumentation/early-east/budget.py) of at most 376.803 on the crossing update.

| Target region, including the named point | Speed required for this example | Extra travel needed above the sum of speeds |
| --- | ---: | ---: |
| Before 1042, X ≥ 1590, Z ≥ −5486 | ≥336.896 | >833 |
| Leaving 1042, X ≥ 1325, Z ≥ −5296 | ≥335.896 | >279 |
| Sample 3700, X ≥ 1525, Z ≥ −5496 | ≥335.119 | >95 |

With no excess travel, reaching the first region at that speed requires at least **378.896** at the mouth. The corresponding exit requirement is **376.896**. For the specified 376.803 ceiling, Mario can retain at most 334.803 in the first region and 335.803 for X ≥ 1200, Z ≥ −5400. The [quick replay](../instrumentation/early-east/README.md) crosses at 376.783966.

This is a conditional transport bound. The mouth ceiling, the ordered corridor crossings, the per-update loss and the individual travel limits are explicit restrictions. A quarter-step can skip part of the projected mesh. The proof does not exclude shortcuts, a different source of speed, extra travel from collisions, or a slower solution using a different turn. The capstone includes both the inequalities and the generated-data checks.

## Can better steering rescue the measured 1042 exit?

The [close42 replay](../instrumentation/into-1042/observations.csv) crosses the mouth on sample 3627 with magnitude 359.25811767578125. Its 73rd movement, sample 3699, ends at X = 1325.4580078125 and Z = −5295.61279296875 with magnitude 287.25811767578125. The [replay verifier](../instrumentation/into-1042/verify.py) checks the nine crossings on the line segments between completed samples, the unit losses and the travel allowances. These observations are measured outside Rocq.

The Rocq result `close42` takes that mouth speed as a ceiling and fixes only the exit X and Z. Even allowing free choice of headings, the distance lower bound exceeds 14,908.918. The first 44 movements could cover at most 14,861.358 with no extra travel. At least 45 movements are needed, so **the exit magnitude is at most 315.25811767578125**. This is at least **20.637908935546875** below the assisted exit magnitude of 335.896026611328125. The proof uses exact fractions and makes no assumption that the assisted magnitude is the minimum needed for every finish.

## Can charging more on 982 rescue the rear turn?

The Rocq result `from_982` uses the [narrow 982 release theorem](charging-limit.md) directly. The returning lateral speed is at most one in magnitude and the remaining reset and steering conditions apply. Let M be that computed release magnitude. For the [19-update flight estimate](../instrumentation/early-east/budget.py), the following inequality is an **explicit hypothesis** on the mouth speed V.

```
V ≤ M − 19 × 2.35 + 1.5 × (√((15 × 1.0001)² − 1.2²) + 4 × 1.0001) − 8.099
```

Rocq proves that M < 401.126 then gives **V < 376.808**. In the exit region X ≥ 1325 and Z ≥ −5296, any final magnitude above **335.808** requires more than 279 extra units of travel. Thus the whole narrow charge class still falls short of the assisted exit with this schedule and zero excess travel. The proof does not establish the flight inequality from the controller inputs. It leaves open wider lateral returns, other flight schedules and approaches that depart from the corridor.

## How different would the last return on 982 have to be?

The theorem `rear_requirements` works backward from the targets. It keeps the ordinary 982 reset and steering conditions, the stated 19-update flight inequality, ordered crossings, unit loss and **zero excess travel**. It makes no initial assumption that sideways speed is small. The flight costs more than 24.318 speed units. With the air return's Z limited by the front plane, the required release implies a minimum magnitude for the air X component.

| Target | Required 982 release magnitude | Required sideways magnitude on the preceding air return |
| --- | ---: | ---: |
| Reach the pre-turn region with at least 336.896 | >403.214 | >28.27 |
| Reach the exit region with at least 335.896 | >401.214 | >8.45 |

The [last-stick sweep](../instrumentation/charge-conditions/README.md#varying-the-last-air-stick) tested all 65,536 ordinary sticks after sample 3582 on the released-A controller route. Of the 9,525 that returned to 982 at Z = −1828, none exceeded 4.197 sideways. A change to that one air stick cannot supply the required lateral speed. An earlier change to the charge, a different flight, added travel from wall contact or a slower turn can fall outside this conclusion.

## Why the low-speed finish does not fit the direct turn

The [new prepared turn](../instrumentation/direct-1042/README.md) uses +336.107208 before 1042 and launches at +329.107208. That saves 0.788818 compared with the earlier +329.896027. The [new Rocq calculation](../proofs/Direct1042.v) still requires **more than 478 extra travel units** to reach X ≥ 1576, Z ≥ −5507 with speed at least 336.107 from a mouth magnitude at most 376.808 in the nine-section model. With zero extra travel, it requires at least 378.107 at the mouth. Combining this with the earlier rear-flight cost above 24.318 requires a 982 release above 402.425 for this particular setup.

Could the [306.045898 launch](t11-facing.md) replace it? Rocq excludes **positive launch speeds through 310 inclusive** under the following direct-route conditions. It does not exclude every T11 route at those speeds.

1. Mario leaves 1042 at Z ≤ −5272 and a signed plane distance at most 50.1. His next reflection finishes at a signed distance of 49.9 to 50.1 on the shared plane of 1189 and 1190. The proof checks the triangle data and binary32 plane coefficients in both generated maps.
2. There is a whole number of updates to the 1189 departure. The last leg can end on any quarter-step. Each quarter contributes one fourth of speed magnitude times floor normal Y in [0.97, 1]. No quarter is slower than launch. The first leg has magnitude at most 360. The second permits one additional speed unit per preceding update.
3. Use the intended unit travel directions before and after the reflection. Along the 1189 plane, the incoming direction component may exceed the outgoing one by at most 0.003. The components normal to that wall are bounded in the respective travel directions by 1.001. Net movement toward the wall on the first leg, or away from it on the second, can exceed the corresponding projected travel by at most one unit each. Combined movement along the positive tangent may exceed the projected total by up to ten units. These are explicit assumptions permitting rounding and some push effects.
4. The last step is the [direct 1510 target](t11-facing.md) with X ≥ 993, Z ≤ −5614 beforehand, velocity from the facing table, squared direction length at most 1.0001 and corrected X ≥ 919. The proof uses the actual facing-table entry for the launch and the same finite position limits as the T11 calculation.

### Where the distance goes

Measure first **across** wall 1189. Its plane offset at the 1042 exit exceeds 796. Getting down to about 50 needs at least three full updates. Getting back out beyond 996 for the T11 query at the lower speeds needs at least 13 more quarters. Thus the two legs take at least 25 quarters together.

Now measure **along** the same wall. The tangent is approximately (+0.508346, +0.861153) in X/Z. A sufficiently westward launch at 310 or less has tangent component at most −0.285. The incoming component must be at most −0.282. Over those 25 quarters this takes Mario farther along the wall than the available separation of less than 502 units, even allowing the ten extra units in his favor.

The faster example uses only 12 quarters after 1189 and has tangent components −0.227126 and −0.229018. Its net displacement along the tangent is −447.195. A separate turn, sufficiently large extra displacement or a different final step can evade the low-speed exclusion. The [three assisted slow finishes](../instrumentation/alternate-1042/README.md) change direction between 1042 and 1189.

## A reachable position before the first reflection

The [floor 1508 replay](../instrumentation/direct-1042/README.md#can-the-controller-reach-the-position-before-the-turn) separates access to the position from access to the motion. At sample 3691, Mario can reach (1839.480347, −2261.216553, −5685.488770) by controller. Replacing only speed and facing there yields a working 1042 → 1189 → T11 turn and pickup at launch speed +329.474121. The actual motion is 45.685333 slower in magnitude and points about 74.7 degrees away. Correcting only the travel direction leads to 1041 and 1042 one update late. The smaller known gap is [after 1042 on the near route](../instrumentation/alternate-1042/README.md). Its remaining problem is how to add 21.584 speed and redirect the motion by about 21.34 degrees by sample 3695 without supplying either value.

## Can an extra reflection close the gap after 1042?

For the `near` route, [the controller tests](../instrumentation/transfer-1042/README.md) and [Transfer1042.v](../proofs/Transfer1042.v) isolate two independent obstacles. In the measured first-person deceleration action, adding standard sign reversals cannot change the 292.392120 speed magnitude after two updates. For queries at least one and at most 768 units away in the positive-X, negative-Z quadrant, the generated static wall geometry also leaves no new contact under the stated projection and height conditions. With an arbitrary first direction followed by the target yaw throughout the second update, a travel cap of 309.64 per update fails even with 0.005 units of coordinate slack. The exact setup, controller coverage and assumptions are [recorded with the replays](../instrumentation/transfer-1042/README.md#what-rocq-checks).

The [alternative through 1041](../instrumentation/transfer-1042/README.md#a-slower-working-approach-through-1041) moves the turn earlier and changes the target position. The longest verified prepared line uses 1185, 1044, 1186, 1041 and 1189. The 1044 exit is (1477.923218, −4398.461914) in X/Z at −321.975891 and yaw −11687. This gives a new sufficient target. Neither the first approach nor that exit has been established by controller at the working speed and heading.

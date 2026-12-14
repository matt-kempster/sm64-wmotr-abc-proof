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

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

Both generated deceleration routines contain the call moving signed speed toward zero by one. The transport proof assumes each later movement loses at least one magnitude unit, counts the entire update crossing the mouth and allows any heading. It tracks excess travel separately, meaning how much farther Mario can travel in total than the sum of the speed magnitudes. Any extra wall movement or rounding gains may be counted there. The proof gives the following implications for the [conditional rear-turn estimate](../instrumentation/early-east/budget.py) of at most 376.803 on the crossing update.

| Target region, including the named point | Speed required for this example | Extra travel needed above the sum of speeds |
| --- | ---: | ---: |
| Before 1042, X ≥ 1590, Z ≥ −5486 | ≥336.896 | >833 |
| Leaving 1042, X ≥ 1325, Z ≥ −5296 | ≥335.896 | >279 |
| Sample 3700, X ≥ 1525, Z ≥ −5496 | ≥335.119 | >95 |

With no excess travel, reaching the first region at that speed requires at least **378.896** at the mouth. The corresponding exit requirement is **376.896**. For the specified 376.803 ceiling, Mario can retain at most 334.803 in the first region and 335.803 for X ≥ 1200, Z ≥ −5400. The [quick replay](../instrumentation/early-east/README.md) crosses at 376.783966.

This is a conditional transport bound. The mouth ceiling, the ordered corridor crossings, the per-update loss and the individual travel limits are explicit restrictions. A quarter-step can skip part of the projected mesh. The proof does not exclude shortcuts, a different source of speed, extra travel from collisions, or a slower solution using a different turn. The capstone includes both the inequalities and the generated-data checks.

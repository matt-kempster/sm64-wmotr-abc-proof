# How slowly can Mario enter nim’s T11 overlap?

**This page covers the ordinary signed-speed and facing calculation.** The [independent-component slide proof](t11-minimum.md) gives a lower clear-start minimum of +305.98699951171875 and a prepared pickup. Both results assume a direct final quarter and corrected X ≥ 919 for the exit.

**+306.0458984375 works in a prepared JP box-star pickup.** From that supplied point on floor 1510 it is also the exact minimum magnitude of the signed speed field for the two wall contacts with corrected X at least 919, under the direct approach conditions below. The [replay](../instrumentation/contact-306/README.md) reaches that minimum at yaw −14480. The game supplies both pushes, the landing two updates later, and the pickup of the box’s own star 174 updates after the pair. A was held across entry. The approach still needs controller access.

nim identified T11. Kieran developed the reference recordings.

## What the minimum measures

After the speed update, Mario's velocity components are the binary32 products of signed forward speed with the sine and cosine of his facing. The table below shows **minimum absolute forward speed**. The yaws in parentheses are witnesses using positive speed. Each row permits any starting position within the indicated X/Z range and includes an attaining example at the stated corner. The proof covers both signs and the full facing table for each of US and JP.

| Starting X at least | Starting Z at most | Both wall contacts | Both contacts and corrected X ≥ 919 |
| ---: | ---: | ---: | ---: |
| 993 | −5614 | 305.9593505859375 (−14496) | 306.045654296875 (−14480) |
| 993.00006103515625 | −5614.00048828125 | 305.9595947265625 (−14496) | **306.0458984375 (−14480)** |
| 995.24603271484375 | −5615.865234375 | 316.3651123046875 (−14304) | 316.463592529296875 (−14288) |

The middle row uses the first binary32 X and Z strictly inside the first row's two boundaries. The last row uses the [controller corner reached by way of 1192](../instrumentation/bypass-1192/README.md).

One quarter-step must bring Mario directly to the upper wall query. Use the floor 1510 grade, X/Z of absolute value at most 7,000 and a finite speed of absolute value at most 512. Use the undisturbed position with no previous push or other displacement changing the query. Test the radius-50 bands and projected triangle edges of 903 and 1034 at Y + 60, with the raw vertex Y ranges and the explicit X ≤ 919 edge. For the final column apply exactly 903 then 1034 with both offsets taken at the original query point. The theorem does not require that every contact comes from one of these starting regions.

## Why ask for X ≥ 919?

At +305.9595947265625 in the middle row, yaw −14496 reaches both walls and leaves Mario at X = 918.968811. On the next update all 65,536 raw stick pairs with inherited A and no other buttons produced a push on 903 alone, leaving him airborne over the death floor. The successful preparation leaves him at X = 919.066589. This motivates the final column. **Whether every successful return needs X ≥ 919 is open.**

At the first row’s exact vertex an earlier problem can arise. In a two-update trial the preceding quarter already hits 1037 and 1038, so Mario never starts the intended step there. The slightly more expensive middle-row approach has a working continuation. A separate two-update preparation works at +306.045928955078125.

## What Rocq checks

1. [T11Ground](../proofs/T11Ground.v) bounds the X and Z coordinates and the 903 plane test after the rounded quarter-step. With independently selectable velocity components the least horizontal lengths are [305.890077 and 316.287704](speed.md#the-last-ground-quarter-step-into-nims-t11). Those are Euclidean lengths. The game's speed field and facing impose additional constraints.
2. [T11Pair](../proofs/T11Pair.v) checks both triangles in the generated maps and locates the edge and correction expressions in the generated wall routines. [T11Post](../proofs/T11Post.v) bounds the combined X correction including rounding. Within the proved range, a pre-push Z at or below −5600.44 forces corrected X below 919.
3. [T11Facing](../proofs/T11Facing.v) checks the velocity setter, its call from deceleration, and every one of the 4,096 sine/cosine pairs from each generated initializer. The game drops the bottom four yaw bits. Negative speeds reverse both components. The proof covers the table and its reversal with small sets of rectangles in sine/cosine space.
4. For each target the proof checks the binary32 predecessor of the claimed speed. Even granting the most favorable horizontal components independently in each rectangle, the resulting query fails the X edge, the 903 plane or the necessary Z condition. Monotonicity of the rounded operations extends the exclusion to all smaller magnitudes. A specific table entry at the claimed speed passes the target, establishing the matching upper bound.

The generated-code checks establish expression shapes and data. The arithmetic proof is conditional on the direct-step model. The JP replay separately validates a continuation from supplied state. Neither result gives a full controller-only movie, a universal minimum over other actions or a proof of the pickup through the game's complete execution.

The [1014 and 1189 study](../instrumentation/fast-reset/lip-turns.md#what-rocq-rules-out) also rules out a direct 1510 quarter at yaw −10503 under its starting-coordinate conditions. With the last five ordinary turns from 1014 unchanged, an uncorrected 1510 quarter from X ≥ 993 toward X ≤ 919 in the westward quadrant requires more than +310. These restrictions apply only to those headings and conditions.

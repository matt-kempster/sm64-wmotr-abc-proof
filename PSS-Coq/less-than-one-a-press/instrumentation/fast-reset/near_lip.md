# Can the last stair or platform edge supply the missing height?

The [controller run](near-pound.md) gets within 8.097 units horizontally. At that point Mario's feet are at **−4484**. We need at least **−4424**, the height at which the third ground-pound rise reaches the intact box in [BBMaths’ pickup calculation](../../docs/box-star.md). I checked whether a second departure from the finish platform could give us those 60 units.

**A regular slide rebound cannot get that high. A punch carrying +26 upward speed can, but it starts too far away.** This is a static [calculator study](near_lip.cpp). No new controller run or emulator test is included.

## Where can Mario leave the ground?

I checked all **5,921,272** integer floor queries across X −7586…−5128 and Z 4118…6525, with query Y −4484. All selected live support. The five local levels are −4587, −4561, −4535, −4510 and −4484. The exterior roof at −2027 lies above the floor selection range for these low arcs.

The deck occupies exactly 591,361 cells. After truncation toward zero these are X −6741…−5973 and Z 5321…6089. The largest drop from the deck is 103. Of the room queries, 5,246,067 give more than the 100-unit drop needed to register off-floor from deck height. Even the nearest of those cells is **320** from the box center, at X −6385, Z 6090. The physical edge is 319 away, but Z 6089 still selects the deck. I allowed each cell its entire continuous preimage, including both endpoints, when computing the minimum.

The horizontal test is strict at 117. From the closest valid release, Mario must cover more than **203 units** toward the box before pressing Z. A drop over any other side costs more. No high static wall lies in the checked area within 200 units of an ordinary ten-unit punch off the deck. The highest point of a +26 arc is −4386. Even its upper wall query at +150 is below the box mesh underside at −4140.

## Give the slide every possible local rebound

At every quarter of the first flight, I allowed a landing on **any** of the five room levels, even if the horizontal position or the earlier collision history would prevent it. The proposed Y must be at or below the floor and the truncated Y must be within 78 below it. During a descent past −4667 even the lowest room floor cannot be selected again. I used gravity before halving downward speed, as in `perform_air_step`, `act_butt_slide_air` and `act_slide_kick`.

| Action | Initial vertical speed | Gravity | Highest Y on first arc | Highest Y after one rebound |
|---|---:|---:|---:|---:|
| Airborne butt slide | 0 | 4 | −4484 | −4452 |
| Slide kick | +12 | 2 | −4442 | −4442 |

On the best hypothetical slide rebound, the first quarter of update 7 snaps back to the top. The rebound gives +14, +10, +6 and +2, gaining 32. This leaves 28 to go. A slide kick's best case leaves 18. The slide-kick comparison even grants a launch from the top. These are upper bounds from a deliberately broad choice of contacts. Neither airborne action directly accepts Z for ground pound. Their ordinary transfer to freefall needs timer above 30 and clearance over 500, far beyond these flights over room support. A death-plane selection, a bonk or a change of action would require separate treatment.

## What about stored upward speed?

Grant a B rollout that lands while still rising and retains +26. Grant a stationary punch off the edge that keeps this vertical speed. This is generous, because keeping A held on the first punch ordinarily selects a jump kick. The stationary punch velocity table in `mario_actions_object.c` tops out at +10. A moving punch's slope routine clears vertical velocity. The off-floor exit to freefall can then accept Z, provided Mario can first travel far enough.

With +26 and ordinary gravity 4, height after *n* complete freefall updates is 26*n* − 2*n*(*n*−1) above launch. Only updates **3 through 11** have at least 60. Even ignoring whether Mario faces inward or outward, he can travel at most **186.270** in the calculation. He misses the nearest edge of the target by more than 16.73.

Here is how the calculator grants every stick, including directions between controller settings. Write *c* and *s* for the normalized forward and sideways inputs on one poll. The sine table check gives c² + s² ≤ 1.0001. For a fixed facing, the absolute speed after poll *i* is bounded by 10 − 0.35*i* + 1.5 Σ|c|. The bound before each of the eleven drags stays above 0.35, even if the true speed crosses zero. So for a projection with absolute forward cosine *u*, each input with *k* updates left contributes at most

```
1.0001 × sqrt((1.5 k u)² + 100(1 − u²))
```

The remaining contribution is (10*n* − 0.175*n*(*n*+1)) *u*. For each square root I used the tangent upper bound √q ≤ (q + a²)/(2a) with a positive *a*. The sum becomes quadratic in *u*, so checking its endpoints and any interior maximum covers every projection. The code also allows a factor 1.0001 for the facing basis and 0.25 units of arithmetic slack. The slack is a calculator allowance, without a formal rounding proof.

There is a stronger directional restriction when Mario leaves over a side facing outward at nonnegative speed. Even if we increase that initial speed, only the negative part of forward speed can help along the inward normal. For the ordinary `update_air_without_turn` formula this negative part stays below 0.36 + 1.151 Σ|c|. The 0.35 drag removes at least the difference between 1.5|c| and 1.151|c| whenever the negative part exceeds 0.36. Closer to zero the same bound holds by restarting at zero. Drag thresholds outside the ordinary range only reduce the negative part or leave a positive speed positive. Using this new bound in the projection calculation gives the following limits.

| Number of updates | Maximum inward movement allowed by the calculation |
|---:|---:|
| 11 | 110.455 |
| 13 | 130.769 |
| 17 | 186.442 |
| 18 | 205.818 |

The bounds increase with the number of available movements because all weights are nonnegative. The first 17 still cannot cover 203. At update 18, reaching +60 requires at least **+37⅓ initial vertical speed**. This is only a necessary condition. This longer comparison assumes uninterrupted ordinary motion, a fixed facing, no corrections, no wind, no further action before Z, and the same arithmetic allowances. It does not exclude entering from farther up the course, carrying a different heading through a collision, or a later grab after breaking the box another way.

## Can the slide timer see the death plane under the box?

The game requires a floor gap over 500 as well as a timer above 30. I checked integer X from −6502 to −6268, Y from −4424 to −4370 and Z from 5653 to 5887, including the boundaries. All **3,037,375** static queries selected 1805 or 1808 at −4484. At these heights the largest gap is 114. Mario would have to switch earlier, carry an unusual floor reading or use a different transition.

The slide kick resets its timer on the rebound. Even granting a 79-unit landing correction, by the next eligible check it has lost at least 479 units from launch. See the [joint study](../../docs/near-finish.md) for the Rocq bounds and their scope.

## Reproduce

From the PSS proof directory in Ubuntu-24.04 with the existing local surface table, run

```bash
p=$PWD
g++ -O3 -std=c++17 -fopenmp -ffp-contract=off -I../../../reference-sm64-decomp/include instrumentation/fast-reset/near_lip.cpp -o build/near_lip
(cd ../../../build/pss-tyler/corner-study && "$p/build/near_lip")
```

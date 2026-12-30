# Six direct freefall starts on 1597

**None of the eight reconstructed first rebounds has a surviving ordinary launch.** All six supplied grounded starts can still leave 1597 in the calculator. The gap is one flight earlier. Even when the timing, height and direction each look promising, the last supported quarter has to send Mario off an edge at that same location.

## Work backward from the quick grounding

[The calculator](incomingDirect.cpp) reads the six direct rows from [the fresh launch scan](fresh14.md). It first reproduces each stored departure exactly. Next it reverses one through four straight quarters of the previous air movement and tests each possible support. Full forward on the movement following the first rebound must give the exact supplied grounded start, with no earlier landing or wall contact. The following table shows the six first rebounds that return to the ground on the very next quarter, all on 1597.

| Grounded speed | Facing | First rebound X | Y | Z | Timings with potential support | After direction | After local drop |
|---:|---:|---:|---:|---:|---:|---:|---:|
| +330 | +32000 | 5239.600 | −253.622 | 5320.748 | 10 | 0 | 0 |
| +330 | +32256 | 5241.621 | −253.419 | 5320.872 | 13 | 1 | 0 |
| +350 | −32000 | 5306.061 | −250.172 | 5346.722 | 18 | 5 | 0 |
| +350 | −31744 | 5308.200 | −249.969 | 5346.538 | 17 | 5 | 0 |
| +350 | −31488 | 5310.334 | −249.766 | 5346.301 | 17 | 5 | 0 |
| +350 | −31232 | 5312.462 | −249.564 | 5346.012 | 16 | 5 | 0 |
| **Total** | | | | | **91** | **21** | **0** |

At the first rebound, the speed is +329.850006 or +349.850006 and facing equals the listed yaw. The full-forward update gains about 0.15 speed. The +330 starts ground at (5245.668, −242.482, 5238.472). The +350 starts ground at (5299.624, −239.707, 5259.459).

There are two more ways to reproduce the supplied grounding on quarter four. Both start on 1599. At yaw −31488, (5342.467, −277.476, 5606.827) needs the capped +37.5 rebound from air update 19 or later. At −31232, (5350.979, −276.401, 5605.670) requires +36 from update 18. Each upward speed keeps Mario above the intervening road until the fourth quarter. Both alternatives fail the earlier launch check before testing direction.

## Where the launch fails

A timing is a choice of the reconstructed rebound, its air update and the quarter of contact on that update. There are 884 timing classes. Each of the six quarter-one rebounds contributes 34 × 4. The two quarter-four rebounds add (16 + 1) × 4. Update 34 also represents all later ages because the backward test already rejects their identical last 15 movements at capped fall speed. These counts measure the interval search, and say nothing about how many controllers can reach a point.

1. The [incoming flight check](incoming1597.md) keeps 91 cases. It allows turns of 512 yaw units per airborne update, a speed change between −2.86 and +0.16, the full contact height tolerance and potential wall pushes. The launch has zero vertical speed and the last supported position has to be within one unit of its support height.
2. The direction check groups release facings into bins of 512, then 128 yaw units. It allows the uncapped slide velocity to point within 1024 units of the release facing, including ordinary positive-speed steering and the slope allowance described in the incoming flight check. The quarter displacement includes the support's vertical normal. Only update 8 quarter 1 remains at +32256. For each +350 row it keeps update 7 quarters 1–2 and update 8 quarters 1–3.
3. A broad rectangle can combine the right height at one position with a drop elsewhere. For each remaining candidate the calculator starts from a specific integer support cell and its plane height, adds the allowed quarter velocity, and checks the two ground wall passes in order. It keeps optional pushes, including overlapping walls, and intersects the result with the required airborne departure. The selected floor must be **more than 100 units below Mario** with ceiling clearance. None of the 21 retains a match.

These are static calculator exclusions for the eight exact reconstructed states. The replay uses a straight, full-forward movement between first rebound and grounding. A different preceding bounce, a different stick direction, wall-assisted grounding, unusual stored velocity, nonzero vertical departure, a different action or a different landing position needs its own check. The downstream transfer into freefall is a separate question.

## Reproduction

Generate `fresh14tight2.log` as in [fresh14](fresh14.md). From the PSS proof folder in Ubuntu-24.04 run

```bash
p=$PWD/build
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/incomingDirect.cpp -o "$p/incomingDirectGeo"
cd ../../../build/pss-tyler/corner-study
"$p/incomingDirectGeo" "$p/fresh14tight2.log" > "$p/incomingDirectGeo.log"
```

Use the `direct` lines for individual masks. Bit zero is contact quarter one. Parallel work can reorder diagnostics. The final line reads `total cases 884 support 91 aligned 21 local 0`.

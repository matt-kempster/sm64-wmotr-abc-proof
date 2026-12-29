# Can the fast returns climb high enough?

**[Updated check on 1244](../../docs/climb1244.md)** This is the original generous screen. The first-update takeoff check allows at most three supported quarters before the drop. With one ordinary rebound it tightens the starting heights to −1222.08 and −875.08. The +282.200378 below is an estimate that already includes the favorable slope.

The two things Mario needs happen on different parts of the slide. The highest recorded point while still carrying at least 285 speed magnitude is Y **−1772.410**. The [backward calculation](pin_feed_inverse.md) needs support above Y −906 for the aligned landing, or above −559 for the cheaper freefall landing. Even allowing several upward steps before that support, these starts don't connect in the calculator.

The [scan](pin_feed_high.cpp) uses 15,254,833 saved and projected starts in six files, plus the overlapping 402,571-row [return bank](return_bank.h). These are input variants, with repeats. Only individual examples have a JP replay. Each start continues in first-person deceleration under [motion.h](../late-1042/search/motion.h) to the first fall, unsupported movement, speed cutoff or sample 4100. Quarter positions include the proposals before collision resolution. The speed comparison below uses only update boundaries.

## What speed could be available?

I granted an immediate slide at each eligible height, even if Mario cannot get the action there. The estimate starts with the magnitude of forward speed and adds ten times the length of the horizontal part of the floor normal, plus 0.25 to allow for rounding. This gives the slide a favorable direction and no friction loss. It assumes the incoming slide vector has the forward speed magnitude. A larger inherited slide vector, another charging action or a second transition needs a new check. This is a numerical estimate, not a Rocq bound on a slide.

| Minimum Y before changing action | Best estimate with any facing | Best with the slope and downhill-facing checks |
|---:|---:|---:|
| −1301 | 282.200378 | 268.314728 |
| −1222 | 276.384247 | 268.314728 |
| −985 | 270.529297 | 268.314728 |

The largest value occurs on floor 1244 at sample 3711. Mario has +277.783844 at Y −1289.375, before granting the estimated increase. The largest downhill candidate has +267.88385 on 1263 at sample 3721. The extra slope check requires normal Y below 0.9998477 and facing within 16384 yaw of the floor direction. It does not establish that the action can run.

The aligned branch requires Y at least −1301 and speed above +285.29. The transfer branch requires Y at least −954 and speed above +281.35. Even the looser −985 screen leaves the second branch short by over 10.82. These implications use the [conditional join](../../proofs/PinFeed.v) with at most five 79-unit gains. It permits four ground snaps and a touch on the rebound floor. A route with a different source of height or a separate landing does not have to meet that assumption.

## Reproduction

From the PSS proof directory, using the same local surface and approach files as [the drop calculator](pin_feed_982.md), run in Ubuntu-24.04

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_feed_high.cpp -o build/pin_feed_high
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_feed_high")
```

The return bank runs down to magnitude 1. The walk set runs to 240, the five other files to 270. Later deceleration from 270 can contribute at most 280.25 even with this allowance. Each block reports the three thresholds in table order. A row count of zero means there was no sample for that statistic. Ties between threads can change the example printed beside a maximum.

# One more steering bin at the pillar

**The 133 / 25 / 16 ending works at +268.84356689453125 incoming speed in the static calculator.** The previous [working program](t11-clock.md) needed +268.89971923828125. Both use ground turn +3034 and launch yaw −13800. The new one takes a slightly more downhill heading through the pillar gap. Moving from −7408 to −7392 is a change of one sine-table bin. To arrive there in the right position the program also changes earlier steering.

## What the whole flight does

The [new input sequence](../instrumentation/fast-reset/t11-clock-arc.cpp) starts at the minimum X and maximum Z corner of the [1033 patch](t11-lip.md) with the same initial action, facing, stored slide yaw and camera conditions. X is 680.325562 and Z is −5775.39453. A remains held. The [trace](../instrumentation/fast-reset/t11-clock-arc.txt) lists the raw sticks through movement 58 and all wall contacts.

| Event | Result |
|---|---|
| Floor 1033, quarter 4 | Takes off at +269.779053. |
| End of movement 21, quarter 84 | X −4573.95654, Z −3251.00488. |
| Movement 22 | Speed +263.473511, yaw −7392. Passes behind the pillar without a wall push. |
| Movements 23 and 29 | Wall 1402 contributes 94.104492 units, then 770 contributes 14.987305. Both air probes and both body probes are counted. Three other contacts move Mario by zero. |
| Movement 34, quarter 1 | Rebounds on 1417 at X −6475.65869, Y −4145.70850, Z −596.64355. Speed +256.875183. Total wall correction 109.091797, with none afterward. |
| End of movement 49 | Gap above the floor 498.620117. |
| End of movement 50 | Gap above floor 778 is 500.019531. Freefall starts on movement 51. |
| End of movement 59 | Y −4408.20850. The last full-stick angle can be in any of the 4,096 bins and Mario still reaches the [low pickup test](box-star.md). |

A speed scan from the [quarter 84 lower bound](t11-clock-focus.md) through this successful speed checks 1,006 binary32 values at the stated starting corner. It holds the ground turn fixed and admits no earlier wall correction through movement 22. The test requires the recorded rebound and freefall clocks. For both the relative instructions and archived-camera raw stick sequence, only the last speed reaches movement 59. At that speed, 16 of the 66,177 patch points pass. All final full-stick directions work at each of those 16 points, with maximum radius 82.327930 rounded up.

This is a conditional continuation using [the ordinary assumptions](t11-corners.md). The search does not establish controller access to the patch from the PSS window. Other steering instructions, starting points and pillar timings may cost less. No emulator test or new Rocq theorem is involved.

## Reproduce

Use the [static tables](rail-all.md#reproduce-the-result) and run from the PSS proof directory in Ubuntu.

```bash
f=instrumentation/fast-reset
n=t11-clock-arc
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
(cd build/t11-static && "./$n" ../../instrumentation/fast-reset/t11-waiting.csv) > "build/$n.txt"
diff -u --strip-trailing-cr "$f/$n.txt" "build/$n.txt"
```

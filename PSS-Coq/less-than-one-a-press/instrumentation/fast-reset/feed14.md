# What reaches the 14 elevated floors?

**Five floors are on the way back up from 982, but Mario crosses them going the wrong way.** The [ground calculator](feed14.cpp) visits them 611,800 times at the end of an update. When Mario faces downhill he's moving backward. When he has positive speed he's facing uphill. None of these visits supplies the usual positive-speed entry into a downhill butt slide.

The [backward screen](pin_feed_inverse.md) asked where an incoming **airborne** slide might rebound. Going across the same floor in deceleration is a different event. It gives us a location to investigate for a fresh launch, with no airborne timer reset yet.

| Floor | Completed updates | Positive speed | Downhill facing | Fastest speed magnitude | Best immediate takeoff with a supplied turn |
|---|---:|---:|---:|---:|---:|
| 1548 | 88,509 | 83,004 | 5,505 | 253.884 | 254.915 |
| 1549 | 167,356 | 78,545 | 88,811 | 254.884 | 255.506 |
| 1550 | 64,565 | 59,761 | 4,804 | 251.794 | None at the selected position |
| 1552 | 152,617 | 107,084 | 45,533 | 256.884 | 258.181 |
| 1553 | 138,753 | 80,422 | 58,331 | 260.884 | 262.002 |

The other nine floors (1597, 1599, 1601, 1602, 1606, 1612, 1614, 1615 and 1619) had zero recorded ground quarters on these paths. The 15,657,404 rows contain repeats and projected walks. Of those, 108,880 reached at least one target on a completed update. Each continuation assumes first-person deceleration through reflections and stops at the first departure, unsupported result, speed cutoff or sample 4100. The two main banks use cutoff 1, the other five use 220 before the next step. No air leg is projected beyond the drop.

## What if we could turn on 1553?

Two lines tie at +260.883850 on sample 3728. The return bank's `walk1205/neighborhood` row 638 is at (1491.491, −898.519, 4857.595) facing −41. Walking bank row 113091, batch 10 ID 364, is at (1590.738, −918.425, 4680.521) facing +62. The second position is the one used in the last column.

I let Mario keep his speed, choose a downhill heading and run a first slide. Each floor gets one fastest endpoint, breaking ties by lower local row then earlier sample. I tried every downhill heading bin and all 4,096 relative direction bins at full stick. The [slide](first_slide.h) starts with velocity along the new facing, followed by the [four ground quarters](relaunch_mesh.cpp). The largest immediate departure from the 1553 position uses facing −27088 and relative direction −64. Mario leaves on quarter four facing −27112 with **+262.001709**. Even if he stays grounded the fastest slide here is +262.102753. The other tested takeoffs also leave over a death plane, which means the floor underneath is far down. It doesn't decide whether Mario can make a later landing.

This test supplies both the action and turn. It does not establish access to either one, or the best outcome at another stick strength. The old +285.298 threshold applies to the original flight with the early rebound. A fresh departure here has its own clock and needs its own backward check.

## Controller evidence

No emulator was run for this scan. In the archived JP upper-arch runs the highest of 1,966 recorded polls was Y −1828.662, over 907 units below the lowest of the 14 floors. The 1,342 cached relaunch rows also had no match in the recorded landing, floor or bounce fields. The [3711 JP route](controls1244.md) goes into freefall before reaching these floors. No controller replay of the projected 1553 lines is claimed here.

## Reproduction

From the PSS proof directory with the local inputs for the [high-point scan](pin_feed_high.md), run in Ubuntu-24.04.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/feed14.cpp -o build/feed14
(cd ../../../build/pss-tyler/corner-study && OMP_NUM_THREADS=4 "$p/build/feed14" --all)
```

Without `--all` the program uses only the return and walking banks. The controller comparison reads the `floor` and `y` columns of `build/{arch_edge,arch_original,arch_restart}.csv` and the `floor`, `landing` and `bounce` columns of `build/{relaunch_jp,relaunch_jp_ext}.csv` in this proof directory.

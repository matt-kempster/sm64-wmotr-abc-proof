# Can a big wall push let Mario leave the road on his stomach?

**The two wall pushes can be much larger than 50 cells. They still fail to produce an ordinary drop at the measured movement sizes.** The [controller transfers](belly-inputs.md) give Mario stomach slide in the right part of the east retreat. The drop matters because the stomach-slide handler chooses freefall after leaving the ground, allowing a later ledge test. Butt slide normally chooses airborne butt slide instead.

This [forward calculator](../instrumentation/fast-reset/belly_outside.py) checks the other side of the [eight-rail backward search](ledge-flight.md). It starts with entire regions of the JP and US static slide. It injects no position, action or speed. These are numerical necessary conditions, separate from the Rocq flight-time theorem.

## Start on any nearby road support

Take the last cell B whose floor actually supplied Mario’s Y. A cell is a pair of X and Z integers obtained by truncating the game coordinates. For a moving quarter-step, take the intended point P *before* its two wall calls. The radius below is the larger of the two absolute changes in integer coordinates from B to P. A previous geometry refresh that pushed Mario sideways without snapping his feet must be included in that distance.

Give Mario every nonrail, nondeath support in X [−7484, −5087], Z [−4330, −1265]. That includes at least 462 cells along either axis around every possible corrected grab position in the [earlier scan](ledge-cells.md). The first tables make **no assumption about how Mario reached B**. Neither the intermediate nor the final push has an imposed distance cutoff.

Start by allowing all 2,690,978 eligible cells up to **850 above the room**, even though the best recorded climbs reach only 680.066 west and 646.004 east. Each entry is a lower bound on the height gain at B for this particular kind of exit. The side is assigned by **where the drop happens**, west for X ≤ −6200, east otherwise. All heights use the room floor at Y −4587.

| Maximum intended change per axis | Minimum gain left for a west drop | Minimum gain left for an east drop |
| ---: | ---: | ---: |
| 10 | 845.049560546875 | 740.00390625 |
| 12 | 844.65185546875 | 738.99365234375 |
| 21 | 758.06787109375 | 709.646240234375 |

On the way into all 46 windows transferred to stomach slide, the measured intended allowance was at most 10 cells. In the separate sweeps of every inherited-A stick leaving the three earlier leads, each of the four moving quarters was within seven cells. The 12-cell row also covers the larger measured moves elsewhere on those lines whenever the initial support is in the stated region. Even under that 12-cell allowance the east record is almost **93 units too low**. Those conclusions do not require the conditional climbing ceiling to be universal. The test would already have considered any lower climb.

At 12 the first wall test allows up to 118 cells of X correction and 71 of Z. The second allows up to 188 and 79. These are independent maxima in a conservative enclosure. They need not be attainable or occur on the same quarter. The first test was allowed as many as three simultaneous contacts, and so was the second.

## Where could a faster departure work?

Restrict B to Y ≤ −3877.9145, the [conditional road ceiling](climb-barrier.md). That leaves 1,751,858 cells. Again, grant access to every one. Count each distinct final cell and selected floor. All surviving drops in this table select death plane 1653.

| Maximum intended change per axis | West | East |
| ---: | ---: | ---: |
| 21 | 0 | 0 |
| 22 | 0 | 2 |
| 23 | 47 | 8 |
| 24 | 138 | 28 |

At 22 both east candidates require at least 708.23388671875 of gain. At 23 all eight east candidates still need at least 706.82177734375. The first surviving west candidates at 23 and east candidates at 24 include heights below the corresponding records. This screen generously allows the slide to come from the very edge of the road.

Now insist that B was reached by an ordinary preceding ground quarter from another support A in the same region and under the same height limit. Allow **50 cells per axis of intended motion** from A to the earlier pre-wall point and all wall corrections. No bound is placed on the net A to B displacement. There are 1,596,886 possible B cells, even allowing a successful snap wherever the height tests permit and without requiring that particular support to beat other floors in the lookup order.

| Maximum intended change from B | West | East |
| ---: | ---: | ---: |
| 44 | 0 | 0 |
| 45 | 0 | 2 |
| 46 | 0 | 7 |
| 47 | 101 | 29 |

The first two east candidates end at X −5717, Z −2940 or −2939. At 46 even the lowest needs **702.371826171875** units of prior climb. The [remaining drop cells and height intervals](../instrumentation/fast-reset/belly_outside.csv) show why the first candidates worth comparing with the two records start at 47 under these assumptions. At 47, **all 101 west cells and 13 of the 29 east cells** have an interval that reaches down to or below the corresponding recorded peak. Those drops still need the preceding movement and all the intermediate heights to line up on one controller path. The radius measures cell changes along each axis. It gives no direct speed requirement.

Permitting both supports to reach 850 above the room and keeping the first intended movement at 50 gives another comparison. With the next intended movement limited to 38, a west drop needs 761.828857421875 or more above the room, and an east drop needs 729.40380859375 or more. This covers much larger pushes than the previous comparison with a 50-cell limit on the *result* of the ground movement.

## Why the wall order matters

The [wall and floor arithmetic](ledge-cells.md) uses rounded binary32 floor heights, integer edge tests and first eligible floor order. The moving quarter from `perform_ground_quarter_step` first uses radius 24 at Y + 30 and then radius 50 at Y + 60. Each call tests every compatible subset of the walls against the same original point for that call. Only a wall forced throughout the relevant region can forbid a miss. The second call starts in the output cell of the first. Its fractional position can vary freely inside that cell. Competing height intervals from different incoming paths are merged to their outer hull. This keeps possible paths while admitting combinations that might not occur together.

The storage area X [−7720, −4860], Z [−4570, −990] is larger than the starting region. Assertions check that **every** intended and corrected cell stays inside it. No output is clipped at the edge. The calculator check for an ordinary drop grants the floor a 0.001 rounding allowance at the strict 100-unit threshold. A ceiling can prevent a drop and is not needed to exclude one.

A separate `--prior 50` comparison without `--first` allows either wall order on the previous support within a 50-cell square *after* its corrections, including the reversed start-of-update poll if Mario is aligned at B. It finds no drop at intended radius 38 from B, and three west candidates at 40. Those earlier candidates illustrate what is lost when the previous intended position and the intermediate wall contact are allowed to vary independently.

These results apply to ordinary static noncamera queries in the unwrapped course, with no shell pseudo-floor or dynamic support. An unaligned Y requires measuring from the actual earlier floor snap. A different starting height unrelated to any such snap, a different departure action, a different region or a longer movement remains outside the test. A possible drop still has to select the right airborne action and reach an actual rail.

## Reproduce

Run from the PSS project with NumPy and SciPy installed. Each run reads the generated mesh. The CSV records a row per surviving drop cell and floor at each checked radius. Radius 44 has no rows.

```sh
python -B instrumentation/fast-reset/belly_outside.py --order none --high --move 10 12 21
python -B instrumentation/fast-reset/belly_outside.py --order none --move 21 22 23 24
python -B instrumentation/fast-reset/belly_outside.py --first ground --prior 50 --move 44 45 46 47 --csv build/belly-outside.csv
python -B instrumentation/fast-reset/belly_outside.py --first ground --prior 50 --high --move 38
python -B instrumentation/fast-reset/belly_outside.py --prior 50 --move 38 40
```

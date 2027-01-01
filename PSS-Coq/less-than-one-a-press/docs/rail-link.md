# Can Mario get the speed and the drop on the same slide?

**Follow-up.** [Checking the first bounce and the flight into the slide](rail-first.md) removes all the short examples below. The figures here describe the search before that check.

**The quickest proposed transfer to the measured landing on 1033 fails this test.** It relied on the slope at one place and a takeoff at another. Longer approaches remain open. The calculation concerns a way of joining nim’s T11 sequence at the second reset, without requiring the usual first reset on 1510. It still allows contact with 1510. It gives no new controller run.

Kieran made the original T11 recordings. BBMaths suggested searching whole boxes of positions. Here we reuse the [earlier return projections](rail-chain.md) near yaw −9600, with the same +297.616 launch ceiling. No emulator, supplied start or change to Mario’s state was used.

## What went wrong on floor 1502?

Count ten airborne updates through the first bounce and landing. Mario gets **one** ground update to accelerate and leave again. The proposal had him bounce on floor 1502 just one air update later, then land on 1033 four updates after that. The old calculation allowed this timetable.

For that timetable the second takeoff needs **X at least 870.15**. This is a necessary condition obtained by reversing the movement to 1502, including wall pushes. The only slope that can supply enough speed in the surviving heading ranges is 1028. Even the most generous takeoff box from it ends at **X below 568.77**. That leaves more than 301 units between the two regions.

| Facing before the intermediate slide | Gain needed | Best allowance anywhere | Best where the takeoff fits | Floor giving that local allowance |
|---|---:|---:|---:|---:|
| −13312 to −12289 | +3.084 | +3.322 | +1.598 | 1511 |
| −12288 to −11265 | +3.084 | +3.322 | +2.137 | 1506 |

Every other heading group fails the speed or turn requirement even with the old slope allowance. The best local allowance falls short by **0.947**. These are favorable upper allowances and a rounded-down requirement. A separate scan of all takeoff boxes for this row agreed with the indexed search. This excludes the stated timing, leaving other ways of bouncing on 1502 open.

## What disappears when acceleration stays with the edge?

Each row fixes the target, the first flight duration, the second bounce floor and the two air times on either side of that bounce. It may contain many positions and timings within an update. The measured target surrounds the recorded +301.093201 landing. The wider test covers all of 1033 at +300.5 or more, with a wider range of facings. **The targets overlap.** Counts are neither distinct controller inputs nor success odds.

| Conditions, added in order | Measured landing | Whole rail |
|---|---:|---:|
| Earlier two-flight table | 41,615 | 77,352 |
| Rewind to the edge, account for steering and a possible immediate drop, still grant the old maximum slope for this time | 32,674 | 60,912 |
| Allow the best selected slope anywhere at that time and heading | 31,153 | 59,144 |
| Require the slope and drop to come from the same landing and movement | **29,717** | **57,861** |
| Additionally ask for at least +300.586 on the whole rail | unchanged | 57,602 |

The controlled comparison is **31,153 to 29,717** and **59,144 to 57,861**. Coupling alone removes 1,436 measured rows and 1,283 wide rows. Including the other movement checks removes 11,898 and 19,491 respectively before the stricter speed test. The +300.586 threshold is the easier +302 exit less the [1.414 allowance](rail-wide.md) on the last grounded slide. The measured target already requires more.

At this stage the earliest measured row moved from 15 to 17 air updates and the earliest wide row from 11 to 13. All of these times exclude the intervening ground update. Both sweeps with 32-unit and 16-unit tiles give the same earliest times at 1,024 yaw units per heading group. The counts above use 16-unit tiles.

## Check the short transfers in the other direction

On the first pass Mario could apparently leave floor 1032 and reach 1507 or 1508 in four air updates. Those were the last two measured possibilities at 18. Each row had eight compatible release boxes to test. Once each wall query was split into smaller pieces, none reached the second bounce. A large wall correction in one part of a cuboid had been available to the entire cuboid.

We checked every local match with at most 19 air updates to the measured target and at most 15 to the wider target. For each row the search tries compatible landing and departure boxes until one overlaps 1033 or they all fail. This uses the original +300.5 threshold for the wider target.

| Target | Total air updates | Local matches | Also overlap the second bounce | Also overlap 1033 |
|---|---:|---:|---:|---:|
| Full rail | 13 | 79 | 0 | 0 |
| Full rail | 14 | 129 | 57 | 57 |
| Full rail | 15 | 171 | 116 | 116 |
| Measured band | 17 | 19 | 0 | 0 |
| Measured band | 18 | 68 | 0 | 0 |
| Measured band | 19 | 123 | 70 | 62 |

That leaves **62 of 210** short rows at the measured landing and **173 of 379** at the wider target. The earliest remaining calculations take 19 and 14 air updates respectively, plus one ground update. These are lower limits within the sweep. A complete flight from a controller history could require more, and routes outside this family could require less.

## Which landings looked promising?

The calculator saves the first passing example per row. Of the 62 measured examples, **49 use slope 1506**. In 16 of those, Mario first lands on 1509. All 62 examples leave on the fourth quarter-step. The ordering of this search influences which examples get saved. These counts do not force any one floor or quarter.

For example, the measured row with seven air movements to the intermediate landing, one to a bounce on 1512 and eleven more to 1033 has this possible connection. Coordinates are rounded outwards.

| Property | Possible range in one matching box |
|---|---|
| Landing floor and tile in truncated coordinates | 1509, X 1488 to 1503 and Z −5552 to −5537 |
| Floor after body pushes | 1506 |
| Facing before the ground update | −11264 to −10241 |
| Gain allowance | +2.065 |
| Takeoff | Quarter four, X 1212.4 to 1216, Y −2315.91 to −2293.53, Z −5377 to −5372.55 |

**What happened on the way in?** [Rocq rules out this seven-update landing](rail-first.md) on height alone. The broader calculator check follows the first rebound, velocity and wall corrections through touchdown.

## What the calculator keeps together

1. Take the [first-flight cover](rail-chain.md#how-the-search-encloses-motion) at each time **t** from 2 through 30. Intersect each landing triangle with 16 by 16 blocks of truncated X and Z. The air lookup uses the incoming height before the snap. Give it the earlier −81 to +1 range relative to the snapped height. Perform both body wall queries at the snapped height, then find the selected floor there. This keeps remote sliding in the calculation. Across times, 331,208 of 2,018,331 possible combinations of landing and body-query blocks had different landing and acceleration triangles.
2. In each integer column in mesh order, a triangle becomes eligible at the first integer Y at least its binary32 height minus 78. Stop the band where an earlier triangle becomes eligible. Check both ends against the table lookup. Keep a separate box for the columns where that floor can still be selected when the drop exceeds 100. Include lower planes. A missing floor gives no takeoff.
3. Keep the landing tile and triangle, the tile and triangle after the body pushes, the possible times and the facing interval together. The slope force uses the selected triangle for this slide. Bound the gain by the [projected slope calculation](../instrumentation/fast-reset/rail1033_edge.cpp) with the full 0.250 slack. Enclose stick rotation, normalization, slope and loss before advancing the uncapped vector. Each supported quarter can update Mario’s height and the floor normal for the next quarter. A takeoff retains his current height. Run both ground wall probes in order. All four quarters can supply the edge.
4. Reverse from the old second-bounce box on its specified floor. Include each possible first contact quarter, every preceding full update, both air queries, the body pushes and gravity. A possible wall push must match both corrected coordinates in the applicable height band. Grant an unchanged position as well. Intersect this release region with the locally generated takeoffs. Use the [turn and acceleration budget](rail-window.md) separately through the intermediate landing, the second bounce and 1033, and over combined intervals. Allow 512 yaw on either ground turn and 513 per air update.
5. For short rows, propagate each compatible release **box** forward until the first surviving connection or exhaustion. Apply the velocity directions allowed by both ends of each leg. On each contact intersect all possible quarters with the required height and horizontal region, retaining the second bounce floor. The second flight starts at zero vertical velocity. The first rebound uses half of the post-gravity downward speed. Each wall query splits the horizontal cuboid into pieces around 16 units wide, with at most 24 per axis. It intersects the result with the original unsplit bound. This additional check is restricted to the short rows specified above.

The [JP and US proof](rail-edge-proof.md) executes the generated takeoff guards. With a floor returned, a grounded butt slide needs Mario’s proposed Y strictly above the rounded floor height plus 100 and the rounded Y plus 160 strictly below the ceiling. The calculator grants headroom. A passing box can therefore still hit a ceiling. The selected pipeline audit passed for both `pss_speed_boundary` and `rail_edge_checked`, with six allowed foundations each and all 240 proof modules connected.

### Limits

* Reuse the cover enclosing 85 headings from −9716 to −9581, two ordinary airborne butt slides of at most 30 air movements each, positive speed, normal gravity, completed in-bounds quarters and one intervening ground slide. No extra lift, canceled movement, stale support, shell, dynamic contact, timer conversion, forced heading change or external action change. The game can sustain a longer flight under other conditions.
* The speed ranges are generous. At the intermediate landing +285 through +303 suffices since +300.5 − 30 × 0.16 − 10.5 exceeds +285 and +297.616 + 30 × 0.16 is below +303. Between takeoff and the final landing use +295 to +318. Even three earlier supported quarters gaining 81 height each, two 81-unit snaps and 195 units of rebound rise cannot bridge Y below −3000 to the rail. The earlier bounds and their assumptions still apply.
* A slope is constant on a triangle. The calculation keeps its identity through the slide, yet allows different coordinates within each tile and different stick choices inside the intervals. Identical tile and triangle pairs at different times share a position hull with a time mask. Wall outcomes, earlier quarters and possible contacts can merge. Passing a test gives an outer bound. The joint test cannot demonstrate that a real controller input realizes any surviving box.
* Rocq verifies the local guards and earlier component results. It does not verify the calculator, every legal departure from the window warp, or a global minimum.

## Reproduce

Generate the near CSV using the commands in [the two-flight report](rail-chain.md#reproduction). From the PSS proof directory with the same tables, use new output names. The two CSV writers refuse to overwrite existing files.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
  "$f/rail1033_link.cpp" -o build/t11-static/rail1033_link
(cd build/t11-static && ./rail1033_link ../near.csv ../edge.csv ../edge-short.csv) > build/edge.txt
python3 -B "$f/rail1033_link.py" build/near.csv build/edge.csv build/edge-short.csv
```

The [calculator](../instrumentation/fast-reset/rail1033_link.cpp) saves one compatible local example for each passing row. The short table separately lists how far the forward check got. A value of 0 means no second bounce, 1 means a bounce only and 2 means an overlap at 1033 as well. The examples can differ. The short pass stops at its first overlap through 1033 for a given row. Its test count is a search cost, and the saved slope may be one of many. The [consistency check](../instrumentation/fast-reset/rail1033_link.py) checks the original keys, nested results, finite coordinate bounds and complete coverage of the short rows. See [the recorded summary](../instrumentation/fast-reset/rail1033_link.txt) for timings and the direct scan of the 1502 case.

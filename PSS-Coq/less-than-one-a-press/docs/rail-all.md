# Can another departure reach nim’s second reset in two flights?

**[Final check of the two flights](rail-drop.md)** The [first takeoff check](rail-remote.md) closed groups 54 and 38. Following both flights from 1509 closes groups 33 and 35. All 105 groups now fail under the assumptions below. The tables preserve the earlier comparisons.

The first geometry pass excluded 101 groups. Three starting on 1509 and one on 1512 survived. All seven specific timing and heading examples from those groups failed on closer inspection. No controller-only route to the box star has been established.

The starting question was whether the [single-flight test](rail-wide.md) threw away a heading that could work after a second takeoff. I returned to all 402,571 archived ground records. I allowed each projected endpoint to start a ground slide immediately, even if the controller history has yet to get Mario out of first-person deceleration there.

Here is what Mario would have to do, in play order.

1. Slide off the starting floor, bounce once and land in a grounded butt slide.
2. Leave the ground again during that very next slide movement. This restores the bounce and the airborne timer.
3. Bounce a second time. Land on 1033 with the bounce spent, fast enough and facing the right way for the final ground movement of the known finish.

**The floor names below identify the support at the start of step 1.** Starting on 1506 or 1509 is different from [landing there in step 2](rail-first.md). This test does not change the earlier exclusion of the [specific departure near yaw −9600](rail1516.md).

Credit goes to nim for T11, Kieran for the original recordings and BBMaths for suggesting cuboids. This is a calculator study with a [Rocq speed and steering bound](rail-all-proof.md). There were no emulator tests or prepared starts.

## Who got a second look?

Each projected ground endpoint comes from continuing first-person deceleration through sample 3795 or until an earlier exit, interruption or prior speed magnitude below 240. Different histories can revisit the same point. The original records all have negative speed. Only their **positive-speed projections** can enter this model. A negative-speed entry, a different steering action or a new way of getting onto the slide needs a separate argument.

| Filter in order | Projected endpoints |
|---|---:|
| Before any one-flight or two-flight filter | 27,125,855 |
| Positive speed | 11,808,837 |
| Y at least −3170 | 6,208,081 |
| Speed at least +269 | 5,392,724 |
| Support after the body pushes and enough speed for the required turn over 60 air updates | 2,729,105 |
| A possible drop on one of four quarters with launch Y at least −2930 | 416,803 |
| After checking the drop against the floor columns, height, available air time and possible gain on the next slope | 193,596 |

The 2,729,105 projections give 2,423,988 distinct position, speed, heading and support combinations. Of these, 357,297 pass the first drop test and 152,256 remain at the last filter. Group these by starting support, 1,024-unit yaw band, 48-unit band of the launch height ceiling and 5-unit band of the launch speed ceiling. That gives **105 groups on 20 starting floors**. A group can have a good heading in one corner and enough speed in another.

## What changed when we kept the movements together?

| Furthest stage reached in the pooled test | 64-unit grid | 16-unit grid |
|---|---:|---:|
| 0. No qualifying first bounce survives | 27 | 32 |
| 1. Bounce, no viable intermediate landing | 38 | 47 |
| 2. Landing, no immediate launch with enough speed and height | 8 | 16 |
| 3. Takeoff, no viable second bounce | 8 | 3 |
| 4. Second bounce, no match on 1033 | 9 | 3 |
| 5. Possible overlap on 1033 | 15 | **4** |
| Total | 105 | 105 |

The coarse pass leaves 45,525 projections in 15 groups. Splitting by landing time and heading leaves 14 groups for the wider target and 13 for the smaller one. At 16 units the same 105 starting groups shrink to four with any overlap, enclosing **6,465** projections. All four still have an overlap after the split. Three groups containing **4,001** projections also overlap the smaller target. These counts describe the size of the groups, not successful trajectories.

The wide test grants all 18,606 integer X/Z columns of 1033, Y −2358 to −2266, yaw −14322 to −13298 and speed at least +300.500. The smaller test surrounds the recorded +301.093201 landing. It asks for X 691.14 to 691.26, Y −2347.32 to −2347.31, Z −5777.92 to −5777.85, yaw −13872 to −13857 and speed at least +301.079. The smaller box is inside the wide one. Neither is a guarantee that Mario can take off from every point in it.

| Group | Starting floor | Facing before the first slide | First launch speed ceiling | Wide timing | Smaller target timing |
|---|---:|---:|---:|---|---|
| 33 | 1509 | −10415 to −10269 | +292.538 | 13 / 8 / 10 | 16 / 8 / 13 |
| 35 | 1509 | −10201 to −10108 | +291.603 | 19 / 8 / 10 | None |
| 38 | 1509 | −6942 to −6644 | +298.042 | 8 / 2 / 12 | 8 / 5 / 13 |
| 54 | 1512 | −12597 to −12591 | +292.936 | 9 / 7 / 12 | 10 / 8 / 14 |

Read **8 / 5 / 13** as eight air updates to the intermediate landing, one separate ground slide, five air updates to the second bounce and thirteen more to 1033. Each entry is the first interval overlap found in the split pass. Other timings could work even if this particular one fails. All four starts lie outside both the old −4196 heading and the old −9716 to −9581 envelope.

### Why an overlap still needs work

Consider group 38's smaller target. Allow the best starting heading in the group (−6942), the easiest target heading (−13857) and both ground turns in full. That leaves **5,891 yaw units** in the air. The [two-flight inequality](rail-all-proof.md) requires a net speed loss of at least **0.010** over the 26 air updates at that turn cost. From +298.042 Mario still needs at least **+3.047** from the intermediate ground slide to reach +301.079. With the whole intermediate heading interval available, the second launch would need at least +299.630. Its pooled ceiling is +299.654. A difference of just 0.024 can come from combining two incompatible headings.

| Group and smaller timing | Necessary ground gain | Necessary second launch | Pooled second launch ceiling |
|---|---:|---:|---:|
| 33, 16 / 8 / 13 | +3.319 | +297.865 | +297.982 |
| 38, 8 / 5 / 13 | +3.047 | +299.630 | +299.654 |
| 54, 10 / 8 / 14 | +3.250 | +297.712 | +297.789 |

The gain column uses the turn between the two endpoints and all air movements together. For the second launch column give Mario the easiest remaining turn from anywhere in the reported intermediate heading band, including a free 512-unit ground turn. These are necessary bounds for the specified schedules, not reachable speeds or global minima.

[Rechecking these timings](../instrumentation/fast-reset/rail_timing.cpp) holds the first flight length, second bounce update and final landing update fixed. The first bounce can happen on any earlier air movement. Split the reported intermediate facing band every 256 yaw units and require both flights and the slide to use that same band. Even granting the slide +10.500, the first leg must reach that band with enough speed to finish. Check the actual slope and takeoff together before the next flight.

**None of the seven reported combinations survives.** Of the [80 timing and heading slices](../instrumentation/fast-reset/rail_timing.txt), 18 lose the intermediate landing at the required height, 56 have no viable departure from it, and six still permit a second takeoff but miss the specified 1033 target. These counts include both target tests. They are not counts of distinct controller histories.

| Group | Heading tested before the middle slide, wide / small | What stops the example |
|---|---|---|
| 33 | −12288…−8705 / −14592…−12289 | All 14 wide slices and eight small slices lose the departure. One small slice misses on the next flight. |
| 35 | −12288…−8705 / no example | All 14 lose the departure. |
| 38 | −10496…−8193 for both | Neither schedule has an intermediate landing in any of its nine slices. |
| 54 | −15360…−12289 / −15616…−12289 | All 12 wide slices and eight small slices lose the departure. Five small slices miss on the next flight. |

Only the reported timing **and its reported facing interval** were split this finely. The same timing at a different heading, or another timing from the same starting box, has not been disposed of by this check.

### What can we rule out without picking a timing?

An [independent slope check](../instrumentation/fast-reset/rail_grades.cpp) goes back to all flight lengths for each of the four starting groups. For each first landing time, grant the longest second flight allowed by height. Recheck the speed and turn with the best slope force available on each of the 465 static support triangles. Include floors the body pushes could select. The floor cannot be above the highest allowed landing by more than 80 units. In each “within 100” column it also has to be at most 100 below Mario at the start of the slide.

| Start | Wide, any selected floor | Wide, within 100 below | Smaller target, any | Smaller target, within 100 below |
|---|---:|---:|---:|---:|
| 33 | 238 | 73 | 231 | 64 |
| 35 | 227 | 60 | 178 | 49 |
| 38 | 248 | 89 | 248 | 89 |
| 54 | 242 | 81 | 240 | 74 |

The [lists](../instrumentation/fast-reset/rail_grades.txt) have only **89 different nearby supports** across all four groups for the wide target. This eliminates 376 as nearby intermediate slopes. A remote slide can use support farther below, so keep that case separate. The grade test ignores X and Z and cannot restore a case lost in the geometry test. The file uses target 0 for the wide test and 1 for the smaller test. IDs after the counts are the nearby supports.

The [next check](rail-remote.md) went back to 1512 at yaw −12597 to −12591. Five slices of the 10 / 8 / 14 example had looked capable of a second departure. None could actually leave the ground on the first slide under the stated conditions.

Three useful misses show why a speed or a floor ID by itself can mislead.

* At yaw +4600, the 19,953 remaining projections on 1488 have launch ceilings as high as +314.059. None finds a viable first bounce.
* The 2,552 projections in group 32 on 1506 appear to fit both targets at 64 units. At 16 units Mario loses the intermediate landing. The 18,795 in group 65 on 1514 at yaw −5792 can still land, but cannot depart immediately with the required budget.
* Starting on 1512 near the old heading, group 57 fails at the immediate relaunch and group 58 gets a second bounce but misses the rail. Starting on that same floor facing about −12594 instead makes group 54 worth a closer check.

## How the calculator bounds the movement

* [First departure](../instrumentation/fast-reset/rail_all.cpp). Recheck the two body pushes and support. Keep facing and the rebuilt slide vector, allowing a perpendicular component up to 10 in either direction. Apply the earlier [slope and velocity bounds](rail-window.md) and allow every takeoff quarter. An initial speed under +269 falls short even with two gains of +10.5 and 60 air updates each gaining +0.16.
* [Height](../instrumentation/fast-reset/rail_regions.cpp). Start both flights at zero vertical velocity. For every duration from 2 through 30, consider all splits between first contact and landing. Allow each contact on any quarter, up to 81 units of upward floor correction and 0.25 units of rounding allowance per phase. The upper height change per flight is at most 166. Before a takeoff, three supported quarters can add at most 238. Even using these ceilings twice, starting below −3170 cannot reach −2358. From the first takeoff there is only one ground movement left, so below −2930 also fails.
* **Turn and speed.** Bound the ground turns by 512 each and each airborne turn by 513. Charge lateral input against the available acceleration using [RailAll](rail-all-proof.md). For each possible duration, use the highest slope gain that could be available within the remaining height. During flight, bound horizontal movement in 16-unit yaw slices. On the intermediate slide, check its gain and velocity on the same selected slope in 256-unit yaw slices. Update the floor normal at each supported quarter. A fresh bounce requires a qualifying floor normal.
* **Wall and floor corrections.** Perform the body and quarter-step wall queries in game order. The selected floor must be eligible for the query height in the same tile. When there are too many possible ordered wall lists, allow each candidate its full optional displacement from the common query point instead of dropping the case. This can admit extra paths. The final CSV column counts such queries.
* **Remaining uncertainty.** Even within a single tile the search can combine different times of the first bounce, different incoming velocities or different contact quarters. In the split pass the first landing time and a 4,096-unit band of facing before the next ground turn stay together. Within that band the peak speed and departure box may still come from different slopes. A surviving row is a test to tighten. It supplies no controller inputs.

These conclusions require ordinary airborne butt slide, the usual gravity, one qualifying bounce per flight, immediate sliding with the stated turn and gain limits, completed in-bounds quarters up to each contact, live static floors and no external lift or action change. Hits that cancel a quarter, a different landing action, extra ground movements, longer flights, negative-speed entries and other finishes remain open. Rocq checks the conditional steering bound and [earlier reset mechanics](rail1516-proof.md). The interval code, geometry, record census and the link to controller reachability remain outside those proofs.

## Reproduce the result

From the PSS proof directory, use the [existing return archive](join1033.md#reproducing-the-checks) for the full sweep. Use fresh output names. The calculator refuses to overwrite its CSV files. The saved 16-unit split pass ran on all 15 coarse survivors in parallel with the finer search. Its archived subset contains exactly the four passes requested by the sequential commands below. The small archived tables can be checked independently without that archive.

```bash
node instrumentation/fast-reset/t11_static.js
f=instrumentation/fast-reset
flags=(-std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f")
g++ "${flags[@]}" "$f/rail_all.cpp" -o build/t11-static/rail_all
(cd build/t11-static && ./rail_all ../../../../../build/pss-tyler/corner-study ../all-departures.csv)
for tile in 64 16; do
  g++ "${flags[@]}" -DRAIL_SUPPORT_TILE="$tile" "$f/rail_regions.cpp" -o build/t11-static/rail_regions
  (cd build/t11-static && ./rail_regions ../all-departures.csv "../base$tile.csv" > "../base$tile.log" &&
    ./rail_regions ../all-departures.csv "../joined$tile.csv" "../base$tile.csv")
  python3 "$f/rail_regions.py" "build/base$tile.csv" "build/joined$tile.csv"
  python3 "$f/rail_regions.py" "$f/rail$tile-base.csv" "$f/rail$tile-joined.csv"
done
g++ "${flags[@]}" "$f/rail_timing.cpp" -o build/t11-static/rail_timing
(cd build/t11-static && ./rail_timing ../all-departures.csv ../../"$f"/rail16-joined.csv) > build/rail-timing.log
python3 "$f/rail_regions.py" "$f/rail16-base.csv" "$f/rail16-joined.csv" --timings build/rail-timing.log
g++ "${flags[@]}" "$f/rail_grades.cpp" -o build/t11-static/rail_grades
(cd build/t11-static && ./rail_grades ../../"$f"/rail-boxes.csv ../../"$f"/rail16-base.csv)
```

[Table checker](../instrumentation/fast-reset/rail_regions.py) · [Initial cuboids](../instrumentation/fast-reset/rail-boxes.csv) · [Coarse groups](../instrumentation/fast-reset/rail64-base.csv) · [Coarse splits](../instrumentation/fast-reset/rail64-joined.csv) · [Fine groups](../instrumentation/fast-reset/rail16-base.csv) · [Fine splits](../instrumentation/fast-reset/rail16-joined.csv)

[Census log](../instrumentation/fast-reset/rail_all.txt). The cuboid file lists group, starting support, minimum and maximum yaw, upper speed in thousandths, projection count, distinct count and the low/high pairs for X, Y, Z. Each base row lists the wide target, group, starting support, minimum and maximum yaw, upper speed in thousandths, projection count, stage reached (0–5 in table order), first rebound times, landing tile/time count, earliest and latest first landing, pooled drop count, second flight duration on the first overlap (61 if absent) and optional wall queries. Rows can finish in any order. The joined files prefix each row with two blocks of six values, first wide and then small. Each block lists first flight length, incoming facing band, second launch speed ceiling in thousandths, updates to the second bounce and updates after it. All six are zero for a miss. These are the first overlaps in search order. They give no minimum timing. The table checker verifies coverage, counts and necessary turn and speed arithmetic independently of the C++ search.

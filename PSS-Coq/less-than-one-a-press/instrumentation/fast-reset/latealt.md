# Where else could the spent bounce land?

**Floor 1541 drops out of all three landing bands around the original finish. Floor 1220 still has eight candidate boxes per band.** A separate, faster band aimed at nim’s T11 fails on every tested tile of floors 1507–1515. Mario runs out of road under him while his old airborne timer still needs support.

Here are the [surviving boxes](latealt.csv), [counts by floor](latealt-counts.csv), [selected failed timer checks](latealt-polls.csv) and [grounded trials](latealt-trials.csv). These answer different questions. A surviving box means the incoming constraints did not rule it out. The trial starts by supplying a point on that floor. It does not show how to reach the point.

## Backward search

The [calculator](latealt.cpp) starts from every upward static triangle at integer X −600…2400 and Z −7000…2100 whose queried height is in [−2700, −1200]. A tile is the part of one triangle in a 96 by 96 grid block. The box includes every possible real X and Z truncating to a retained integer cell. It includes the full range of queried floor heights. Its corners can be outside the triangle.

| Band | Incoming speed | Facing | Floors still open | Tiles still open | Tile/landing-quarter pairs still open |
|---|---|---|---:|---:|---:|
| 0 | +288.390625…292 | −23632…−23201 | 75/106 | 995/2187 | 3615/8748 |
| 1 | +288.390625…292 | −24145…−23633 | 77/106 | 1057/2187 | 3887/8748 |
| 2 | +288.390625…292 | −23200…−22688 | 71/106 | 925/2187 | 3389/8748 |
| 3, T11 neighborhood only | +305…315 | −14800…−13700 | 0/9 | 0/205 | 0/820 |

Use `q1_lo` and `q1_hi` for the earliest and latest air updates left on quarter 1. Blank means excluded. The other three pairs work the same way. Each window is an outer bound. Its endpoints need not be attainable. Some high floors permit landing before the first compulsory timer check.

* **1541.** All 77 tiles and four quarters fail in all three bands. For band 0 only four quarter-one tiles need a second pass. Their latest possible incoming movement initially shrinks to 39. The forward height envelope for update 39, quarter 1 then forces unsnapped Y ≥ −1950.002. Working backward again, two fail at the fifth poll and two at the eighth. A poll is counted from the start of the landing update, inclusive.
* **1220.** All eight remaining tiles in each band lie within X 1456…1608, Y −1855.403…−1817.188 and Z −1913…−1529. The possible times span updates 37–45. On the adjacent 1583 and 1584 only seven tile/quarter pairs survive in band 0, all quarter 1 on update 41 or 42.
* **1510.** For example, X 993…1032, Y −2369.00024…−2360.19214 and Z −5650…−5584 survives band 0 on updates 45–51 for quarters 1 and 2, or 44–51 for quarters 3 and 4. This is a slow landing with the wrong facing for the established T11 exit. With the faster band 3, every landing on 1510 and 1515 needs update 43 or later. That means at least 13 late checks. No reverse path passes more than nine. The failed checks all lie in X 2380…2720, Y −1835…−1609, Z −6544…−4167. Across all nine floors 597 of 820 failures are at X ≥2380.

## How the time bounds work

1. Carry each of the [86 downward launch cases](late1541.csv) forward vertically from the first bounce. Use its own earlier downward speed bound up to 75, every first support height within the ±1 square and ordinary binary32 gravity. The flight is below the whole search by update 60. Allow contact anywhere from 80 below the floor up to floor height to cover the lookup tolerance and truncation. The forward calculation here bounds time and height. It does not require the first and last horizontal positions to connect.
2. Reverse the final partial movement and then each full movement, permitting 513 units of turn per update, speed change −2.86…+0.16, any compatible trig bin and ±0.002 coordinate slack per quarter. Undo both air and frame-start wall passes with the [wall preimage calculation](pin_turn_geometry.cpp). Air update 31 has completed at least 27 gravity steps after the first rebound. At that point the vertical speed is between −75 and −70.5, so allow 17.62…18.76 units of reverse rise per quarter.
3. A poll comes after the frame-start wall pushes. From update 31 on, staying in airborne butt slide requires some eligible floor no more than 500 below. Grant any projected floor triangle from 501 below up to 80 above, ignoring selection order. Intersect the poll box with the hull of all surviving support candidates. Failure at the kth poll from the end leaves at most k−1 late movements. Recompute the unsnapped arrival height over surviving times, then repeat until no more times drop out.
4. This argument requires continued airborne butt slide, the spent bounce, ordinary steering and gravity, no canceled quarters, no ceiling or other height correction and no intermediate action change. The reverse calculation does not impose a particular stick sequence. The support checks are necessary conditions. They do not amount to replaying a flight or certifying the whole calculator in Rocq. The [report generator](latealt_emit.py) checks the highlighted poll boxes and prints all phase counts.

## What happens after a supplied landing?

The [forward trials](latealt_trials.cpp) use the existing static slide calculation. For each surviving box, sample every fourth integer in X and Z from the low bound, adding a quarter unit away from zero. Require ground entry with the specified floor, ceiling clearance, unchanged initial wall passes and an unobstructed air probe. Supply +291.265625 speed, yaw −23216, −23888 or −22944 for bands 0, 1 and 2 respectively. Try full stick at −3376, 0, ±8192 and ±16384 relative to stored slide yaw.

Of 4,756,356 starts, 1,338,345 launch within the first ground update at speed ≥280 and complete two fresh air movements. Of those, 435,569 complete 30 movements with the [aligned schedule](pin_feed_actions.md) of +13344 through update 18 and +11760 thereafter. **All 435,569 switch to freefall at 31 with that schedule.** The smallest clearance is 575.163574, on 1220 in band 1. The [separate 1220 search](late1220.cpp) changes the steering schedule. That matters because the fixed schedule is only one continuation.

* On 1220, all 62,622 sampled starts launch and 58,244 last through update 30. For instance, X 1456.25, Y −1855.10278, Z −1909.25, speed +291.265625, yaw −23216 and relative stick 0 leave on quarter 1 at X 1398.78882, Z −1953.63513, speed +291.87149 and yaw −23244 above 1653.
* No sampled launch clears the same test on 1510 (50,562 trials), 1583 (10,266) or 1584 (20,910). These misses only concern the sampled sticks and entries in bands 0–2. Band 3 has no survivors to sample.
* The trial CSV uses one-based data rows of the surviving-box file as `tile`. The example shown in each row maximizes completed ordinary air movements, then takeoff speed. The `min_gap` column applies to all timeout cases on that tile. It need not be the example’s gap.

The [alternate surface table](lift41cast.md) gave the same surviving X/Z, speed, heading and time windows and the same trial totals. Heights changed slightly. The best clearance became 575.164062. This checks sensitivity to the surface model. It is separate from actual Wii VC gameplay.

## Reproduction

From the PSS proof directory in Ubuntu-24.04, use the prerequisites in [the 1541 time check](late1541.md#reproduction). Keep assertions enabled.

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
for f in latealt latealt_trials
do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "$src/$f.cpp" -o "build/$f"
done
for mesh in primary alternate
do
  geom=$p/../../../build/pss-tyler/corner-study
  if [ "$mesh" = alternate ]; then geom=$p/build/lift41cast; fi
  out=$p/build/latealt-$mesh
  mkdir -p "$out"
  (cd "$geom" && "$p/build/latealt" "$src" "$p/build/spent1541check.log") > "$out/main.csv"
  (cd "$geom" && "$p/build/latealt" "$src" "$p/build/spent1541check.log" t11) > "$out/t11.csv"
  python3 "$src/latealt_emit.py" "$out/main.csv" "$out/t11.csv" "$out"
  (cd "$geom" && "$p/build/latealt_trials" "$out/latealt.csv") > "$out/latealt-trials.csv"
  cmp "$out/latealt-counts.csv" "$src/latealt-counts.csv"
  cut -d, -f1-4,7-20 "$out/latealt.csv" > "$out/keys"
done
cmp build/latealt-primary/keys build/latealt-alternate/keys
for f in latealt latealt-counts latealt-polls latealt-trials
do
  cmp "build/latealt-primary/$f.csv" "$src/$f.csv"
done
```

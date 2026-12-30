# Does truncating the surface reciprocal change the rebound search?

**No timing case changed its verdict.** The [alternate results](lift41cast.csv) differ numerically from the [baseline](lift41.csv) in 76 of 164 rows. Both tables still reject all 164 exact targets and all 164 scheduled transfers into the 1541 landing rectangle. This is a sensitivity test for one conversion. It does not identify the behavior of a particular Wii Virtual Console release.

## Which rounding behavior is at issue?

[Dolphin’s investigation of the Wii Virtual Console platform drift](https://dolphin-emu.org/blog/2018/07/06/dolphin-progress-report-june-2018/) located a particular double-to-single conversion that drops low bits even with round-to-nearest selected. [Dolphin’s reproduction](https://github.com/dolphin-emu/dolphin/pull/7013) concerns Bowser in the Fire Sea. Whether the PSS surface loader takes the same Wii execution path is unknown.

The original JP and US N64 builds in this workspace match the repository’s region checksums. Both contain the double divide, conversion to single, store and three single multiplies for surface normalization. The divide and conversion occur at file offsets `0xfe838 / 0xfe83c` (JP) and `0xffba8 / 0xffbac` (US). The local GCC 12.4 rebuild instead uses a single divide in this function. The original builds are the relevant evidence for this candidate. Only a Wii VC observation could establish what the Wii actually does here.

## The single change

In the local decompilation, `src/engine/surface_load.c`, function `read_surface_data`, lines 323–326, 349–352 and 372, the game takes the integer cross product of the vertex differences, converts the three components to binary32, then computes the sum of their squares and its square root in binary32. The literal `1.0` in `mag = (f32)(1.0 / mag)` makes the division binary64. The game multiplies the stored reciprocal into each normal component and evaluates the origin offset in binary32.

The [reconstruction](lift41cast.cpp) matched every original normal component and origin offset bit for all 1,126 triangles using nearest rounding. It then replaced **just the narrowing conversion of this reciprocal** with rounding toward zero. The quotient is positive. If the nearest binary32 number is too large, the calculator takes its immediate predecessor. It checks the resulting number against the binary64 value and its next binary32 neighbor. Square root, division, subsequent arithmetic and air movement retain their earlier rounding rules.

| Check | Result with the alternate conversion |
| --- | --- |
| Reciprocal changes | 580 of 1,126 |
| Normal changes | 580 |
| Origin offset changes | 499 |
| Floor, wall or ceiling reclassification | 0 |
| Projection-axis changes | 0 |
| Normal yaw changes | 0 |
| Crossings of the 0.9848077 bounce threshold | 0 |
| Different floor or height at the 41 rebound centers | 0 |

The planes of 1601 and 1606 are unchanged. Floor 1602's normal Y changes from 0.990651608 to 0.990651548. On 1541 it changes from 0.995059371 to 0.995059311. In the 1541 destination rectangle the three queries at Z −2785 rise by 0.0001220703125, from −1942.505615234375 to −1942.5054931640625. The other six stay at their original heights.

## What happens on the slide

The [same inverse program](lift41.cpp) reloads the alternate table, including the spatial partitions. Every target keeps its original X/Z, speed, facing, age and later landing quarter. The calculator recomputes the Y envelope from the selected mesh. The supplied center Y is only a consistency check, and an independent lookup confirmed the new heights and floor IDs at all 41 centers.

| Test | Original openings | Alternate openings |
| --- | ---: | ---: |
| Exact post-bounce speed | 0 | 0 |
| Any nonnegative lift, ignoring the later deadline | 0 | 0 |
| Any vertical speed compatible with the later deadline | 0 | 0 |
| Descent through −75, discarding both speed and deadline, after refinement | 86 | 86 |

All per-quarter counts agree. In the scheduled transfer, 63 cases force earlier contact and the other 101 lack the necessary drop. The largest scheduled drop stays 30.2480774. The mildest unresolved descent still needs at least 30.9814453125 downward and the most generous later landing permits at most 1.430914 downward. The 86 remaining intervals with a different deadline are unresolved calculator cases, not evidence of a playable route.

The four drop columns each change in 64 rows. The largest absolute movement of an upper bound on the drop is 0.00048828125, or 0.000244140625 for the scheduled test alone. Thirty-two rows change the lower bound on scheduled launch speed, by at most 0.0001220703125. No other field changes. The [original hypotheses](lift41.md) still apply. The alternate table has no independent Rocq certification.

## Does the continuation still work?

I reran [the forward check](rebound19forward.cpp) in the directory containing the alternate table. Both sets of output boxes matched the original CSVs byte for byte. In the 1541 landing square, all 134,242,305 binary32 X/Z pairs still launched. The 97 distinct exits all reached BBMaths’s inner pickup geometry after 1585 and freefall. This supplies the landing action, speed, heading and steering schedule. It checks the movement and clearances through the ground pound. It does not replay controller inputs or object interactions on Wii.

## What about accumulating speed on 982?

The [normal-entry charge](../east-charge/README.md) repeatedly lands near the same point. On both tables, the integer query (−5742, −1828) on 982 gives Y −3925.2431640625. The signed distance to wall 768 is exactly 50 there, and the slope yaw on 982 stays −102. In the very slippery slide update the Z acceleration term changes from 1.12140583992 to 1.12140572071. For **all 29,917,185 binary32 input Z components from +32 through +401** the rounded sum is identical before multiplication by the loss factor. This local check holds the incoming component fixed. It leaves the sideways component, the earlier steering, wall pushes and any divergence over 1,334 returns open.

The slippery ground-wall branch in `common_slide_action` also uses a double literal in `slideSpeed *= 0.9`. This branch requires a wall-hit result. The immediate takeoff path uses the left-ground result instead. This experiment changes only the reciprocal.

## Can a tiny change still change an action?

Yes. These [synthetic queries](lift41queries.cpp) test the exact 100-unit ground departure and the integer 78-unit floor tolerance. They supply the coordinates directly. Neither a preceding controller path nor a complete pickup is implied.

| Synthetic ground quarter on 1541, X, Y, Z | Baseline gap | Alternate gap | Decision |
| --- | ---: | ---: | --- |
| 2000, −1841.80712890625, −2778 | 100 | 100.0001220703125 | Stay → leave |
| 1494, −1842.5054931640625, −2785 | 100.0001220703125 | 100 | Leave → stay |

Both wall checks leave these endpoints unchanged and there is room overhead. At the first point, truncation lowers the returned floor height from −1941.80712890625 to −1941.8072509765625. The game tests a **strictly greater** gap than 100. One representable step changes the branch. At the second point, the floor shifts by the same amount in the opposite direction.

An isolated floor query at (220, −2483, −6820) selects 1491 in the original table and 1493 in the alternate table. Both return −2405. The change in surface ID comes from 1493, whose height goes from −2404.999755859375 to −2405. It is now eligible at exactly 78 units below the surface and wins in the floor search order.

The two [supplied remote starts](../../docs/remote-slide.md) still take off. The first quarter from 1088 keeps +350.429016 and its gap goes from 122.807617 to 122.807861. The 1541 example keeps +358.672974 and its gap goes from 172.972290 to 172.972168. Its Z changes by one binary32 step, from −2489.225341796875 to −2489.22509765625. The original test asserts the baseline Z exactly, so the [two-table check](lift41queries.csv) verifies each expected value separately.

## Reproduction

From the PSS proof directory in Ubuntu-24.04, use the same mesh export and [two-group log](spent1541.md#reproduce). The alternate mesh stays in its own build directory.

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
out=$p/build/lift41cast
mkdir -p "$out"
for file in lift41cast lift41 lift41queries rebound19forward
do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "$src/$file.cpp" -o "$out/$file"
done
cd "$out"
./lift41cast "$p/../../../build/pss-tyler/corner-study/surfaces" \
  "$src/spent1541-1606.csv" "$p/build/spent1541check.log"
./lift41 "$src/spent1541-1606.csv" "$p/build/spent1541check.log" "$src" > lift41cast.csv
cmp lift41cast.csv "$src/lift41cast.csv"
(cd "$p/../../../build/pss-tyler/corner-study" && "$out/lift41queries" near) > queries.csv
./lift41queries chop >> queries.csv
cmp queries.csv "$src/lift41queries.csv"
./rebound19forward "$src/spent1541-1606.csv" > forwardCast.csv
./rebound19forward "$src/spent1541-1606.csv" "$p/build/spent1541check.log" > extraCast.csv
cmp forwardCast.csv "$src/rebound19forward.csv"
cmp extraCast.csv "$src/rebound19extra.csv"
```

The generated `planes.csv` records the two reconstructions and their bit differences for every face. Mask bits 1, 2, 4 and 8 identify X, Y, Z and origin respectively. `baseline_mask` compares the ordinary calculation with the export, while `cast_mask` compares the two calculations. The generated `centers.csv` records every center and the alternate floor query.

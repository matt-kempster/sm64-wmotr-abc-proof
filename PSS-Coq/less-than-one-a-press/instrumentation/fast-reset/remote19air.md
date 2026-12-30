# Can a remote slide feed the 41 early rebounds?

**The previous support can be removed altogether.** Start the inverse check at the instant Mario leaves the ground. Give him any preceding position, any grounded travel direction and any incoming action, provided the launch ends with an ordinary positive-speed, zero-lift airborne butt slide and the game’s greater-than-100 drop. The [calculator](remote19air.cpp) still rules out each of the [41 working regions](../../docs/rebound19.md) on all four possible contact quarters.

| Floor | Timing cases | Earlier landing forced in every slice | Remaining cases with inadequate drop | Open |
|---|---:|---:|---:|---:|
| 1606 | 72 | 63 | 9 | 0 |
| 1601 | 92 | 0 | 92 | 0 |

The original test used the drop before testing for prior support. Its 70 possible drops reappear in the `loose_drop` column of the [per-quarter table](remote19air.csv). The new test requires Mario to **stay airborne** through every earlier quarter. Of the original 70, 63 now force an earlier landing and the other seven have a maximum estimated drop of 1.982 units at row 29, quarter 4. Across all 164 cases the maximum remaining drop is 28.58304, at row 41, quarter 4. None reaches a death-plane query at takeoff.

## Why checking the earlier quarters matters

In the normal air step, the game resolves both wall pushes and queries the floor. As soon as Mario’s intended Y is at or below that floor, the quarter reports a landing and the quarter loop ends. Even insufficient ceiling clearance reports a landing. A bounce there would spend the first bounce before reaching the intended spot.

For example, row 10 aims to rebound on update 3, quarter 1. With one broad height interval, after accounting for the other earlier contacts, the first quarter of the first air movement must be inside X 3521.680420–3611.583740, Y −530.693542 to −523.421814 and Z 6807.062988–6849.541016 (rounded for display). The expanded integer query rectangle X 3521–3611 and Z 6807–6849 with feet Y −531 to −523 selects floor 1616 throughout. Its height lies between −510 and −486. Even the highest possible feet are below the lowest floor height. Mario would land immediately.

## How the check works

* Enlarge every original rebound by ±1 in X and Z, ±0.125 speed and ±16 yaw, as in [the earlier entry screen](rebound19.md). Keep the contact update and floor fixed. Use the accepted floor snap bound, starting at 79.05 below the possible contact heights through 0.02 above.
* Divide that unsnapped Y interval into eight adjoining closed slices. Keep a terminal quarter only where the selected floor can be the target and the feet can be at or below it. Use the same static mesh, inverse wall queries, per-update steering allowance of 513 yaw units and speed change from −2.86 to +0.16. Before gravity the vertical velocity on update j is −4(j−1). Undo one quarter by adding j−1 to Y. Gravity runs after the quarter loop, including on the rebound update. The first bounce then gives upward velocity 2j.
* At every earlier quarter retain only possible positions with Y strictly above the selected floor. Finally require the ground departure Y to exceed its floor by more than 100. The calculation uses closed intervals when retaining the strict side, so near-equality can only add false positives. Each cell uses integer-truncated XYZ for floor selection and binary32 Y for the comparison. The first eligible triangle in the fixed list can only shift earlier as integer Y rises. When both endpoint queries select the same triangle, the whole Y interval selects it. Otherwise test each integer Y separately. Take the hull of all surviving pieces before continuing backward.
* The CSV’s four counts `snap_fail`, `early_landing`, `drop_fail` and `open` partition the eight slices. Bit zero in `earlier_quarter_mask` denotes the first quarter after takeoff. Higher bits count forward. These are the quarters where a reverse slice became empty. The launch bounds cover only slices that make it back to takeoff. The maximum drop and death-plane flag use those slices individually, before union.

This is a finite static calculator exclusion. It assumes no earlier action change, canceled movement, exceptional vertical adjustment, wind, dynamic surface, or alternate way of entering the air action without the drop test. The procedure ignores steering costs before the launch and does not require nearby support. Inverse flight and wall coverage remain separate from any Rocq terrain check.

## Reproduction

Use Ubuntu-24.04 from the PSS proof directory with [the two-target log](spent1541.md#reproduce) and the existing static mesh export.

```bash
p=$PWD
src=$p/instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  "$src/remote19air.cpp" -o build/remote19air
cd ../../../build/pss-tyler/corner-study
"$p/build/remote19air" "$src/spent1541-1606.csv" "$p/build/spent1541check.log" 1 > "$p/build/remote19air-wide.csv"
"$p/build/remote19air" "$src/spent1541-1606.csv" "$p/build/spent1541check.log" 8 > "$p/build/remote19air.csv"
cmp "$p/build/remote19air.csv" "$src/remote19air.csv"
```

The unsplit run prints the row 10 witness and leaves one unresolved interval at row 23, quarter 1. That first-update, first-quarter case has no earlier air quarters. Splitting the unsnapped heights tightens the inverse positions enough to remove the spurious drop.

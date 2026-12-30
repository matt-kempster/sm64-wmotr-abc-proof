# Can these early rebounds come from a fresh slide?

[Read the results and the 41 cuboids](../../docs/rebound19.md) · [Continuation calculations](rebound19forward.md) · [Reverse calculator](rebound19.cpp) · [164 entry records](rebound19entry.csv) · [Rocq](../../proofs/Rebound19.v)

## What the calculator supplies

We start just after Mario has spent the first bounce and work backward. For each row, widen the original X and Z by ±1, speed by ±0.125 and yaw by ±16. Row 19 uses the JP pickup center. Each box retains its specified floor and age. The floor-height bounds include all integer X/Z queries on that triangle inside the enlarged box. The [data check](rebound19cells.py) verifies that all the forward regions fit inside, with matching speeds, yaw, timers and floors.

A rebound on air update j has upward velocity 2j here. For each possible contact quarter, undo that many quarters of the last update and four per earlier update. Start with an unsnapped height interval from 79.05 below the floor through 0.02 above. Each reversed update budgets 513 yaw units and a speed change from −2.86 to +0.16. Allow 0.002 units for inverse position rounding at each quarter. The initial vertical speed is zero. The reverse uses the [wall preimages](fresh14.cpp) before each translation and at the frame boundaries. Whole enclosures can contain impossible combinations of coordinates and controls.

The entry CSV gives the possible **departure** XYZ intervals after the final ground walls. Its gap column is an upper bound from static floor queries. In a fixed integer X/Z cell the first eligible floor in the list changes monotonically in list order as integer Y increases. Where the two endpoint queries disagree we check every integer Y. A `live` row sees only ordinary floors. The four `road1602` rows have the extra ordered-floor check for the JP example.

A `separated` row can also select the death plane in the inverse calculation. Keep those Y ranges and undo the two ground wall tests. Allow ±94 on both axes independently and one unit of height error at the previous support. Also undo an optional pair of wall passes before the first ground quarter, since the pre-action collision check can shift Mario. The last six columns enclose the resulting support query and projected height, rounded outward with room for the 1/8 height error. The calculator independently enumerates static surface cells there. All 70 of these rows have zero matching supports.

## What Rocq checks

[Rebound19Cells.v](../../proofs/Rebound19Cells.v) carries the 164 numbered enclosures. The proof checks every key from 0 through 163 in order and tests the corresponding boxes. It uses the generated JP and US meshes and the existing movement, speed, steering, casting and floor-height proofs.

* **Movement.** For an ordinary high positive slide, the squared magnitude of the uncapped horizontal vector differs from the square of the rounded speed by at most 1/4, with both components in [−512,512]. For one to three `Rebound14.leg` air updates ending at no more than 360.4, even the loose loss allowance of 3.092 per update keeps the launch below 370. The ground expression uses the normal’s Y component in [−1,1], divides each component by four and adds to a finite map coordinate. The resulting attempt differs by at most 94 per axis. No facing-to-travel angle test is needed.
* **Live floor.** In the departure corridor every qualifying projected static face satisfies 14X − 100Y ≤ 107200. Every packed departure has 14X − 100Y ≥ 98950. Allowing 1/8 for the selected height still keeps the gap below 83. The exact binary32 greater-than test against floor height plus 100 fails. For row 19 the proof additionally checks the floor-1602 triangle and its 78-unit eligibility comparison, and proves the guard fails for any selected floor at least as early by first-vertex height.
* **Death plane.** A prior supporting point would have to lie in one of three regions that are strictly separated from every upward triangle by an axis or a tilted plane. The proof checks these against both generated meshes, including the height error between a projected point and the binary32 queried height.
* **Limit.** The exported `blocked` theorem uses `bridge` for coverage by the calculator. In particular, any actual departure must have the enclosed query, and a very low selected face must be among the cases with a prior support enclosure whenever the motion budget holds. This is a conditional exclusion. The theorem does not execute the reverse calculator, prove arbitrary controller reachability or validate the downstream object logic. Exceptional position or velocity changes, a different initial vertical velocity, a missing quarter, or starting a slide with no support within one unit of Mario’s feet require separate treatment.

## Reproduce

First reproduce the [two-target log](spent1541.md#reproduce) and the [forward tables](rebound19forward.md#reproduce). From the PSS proof directory on Ubuntu-24.04, using the existing static mesh export, run

```bash
p=$PWD
src=instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  "$src/rebound19.cpp" -o build/rebound19
(
  cd ../../../build/pss-tyler/corner-study
  "$p/build/rebound19" "$p/$src/spent1541-1606.csv" "$p/build/spent1541check.log" > "$p/build/rebound19entry.csv"
)
cmp build/rebound19entry.csv "$src/rebound19entry.csv"
python3 "$src/rebound19cells.py"
```

The default Python check is read-only. For intentional changes, update the source CSV first, then use `--write` to regenerate the table and review the diff. Run the PSS proof pipeline from this directory in Ubuntu.

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Rebound19 rebound19_checked
```

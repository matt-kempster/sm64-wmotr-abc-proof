# Can wall pushes rescue the late freefall on 1541?

**No, for the 987 timing cases under the [ordinary transfer conditions](late1541.md).** Even the most generous movement calculation still needs **452.653 units east**. The largest upper bound is **224.869 units**. That leaves a gap of at least 227.784 units even if we combine the best movement and the largest correction across different cases. Keeping each flight together raises the minimum shortfall to **249.163 units**.

The earlier calculation put the change from airborne butt slide to ordinary freefall on air update 31. Once in freefall Mario keeps his facing. We allow ten units of sideways steering every update in freefall and the full 513-unit yaw allowance before it. We also allow every quarter of landing that survived the vertical test, including cases that have no demonstrated launch.

[Calculator](latepush.cpp) · [All timing cases](latepush.csv) · [Local Rocq argument](../../proofs/LatePush.v)

## Which walls could help?

There are only three wall pairs to consider once a useful push becomes possible. A single wall query can touch both triangles of a pair. The table counts candidates in the calculation, so a listed wall need not be reachable.

| Pairs that might push east | Timing cases | Minimum required X | Upper bound on added X | Minimum shortfall |
| --- | ---: | ---: | ---: | ---: |
| None | 314 | 995.704 | 0 | 995.704 |
| B | 163 | 1,736.265 | 70.998 | 1,665.267 |
| B and C | 146 | 2,055.374 | 92.376 | 1,962.998 |
| A and B | 59 | 452.653 | 203.490 | 249.163 |
| A, B and C | 305 | 931.851 | 224.869 | 706.982 |

The tightest comparison within a single case is row 41, first contact on quarter 4 and landing on update 39, quarter 3. It needs +452.653, but only A and B remain possible, for at most +203.490. That leaves **at least 249.163 units**. The supplied JP example on row 19 needs at least +730.554 against the same upper bound at its closest approach.

A means 1292 and 1293, B means 1296 and 1297, and C means 1298 and 1300. A wall that changes the action, stops a movement quarter or redirects facing changes the model. Those routes and other landing targets remain open.

## How the two directions meet

1. **Keep each time separate.** Start at the first rebound with the previous ±1 horizontal square, ±0.125 speed and ±16 facing. Grant all downward launch magnitudes from 30 to 75. Narrow the post-bounce velocity by retaining the outside brackets of two monotone binary32 searches over 18 subdivisions. The unsnapped crossing on 1541 must be in Y [−1958, −1940]. Compute the whole flight’s possible heights from the surviving endpoints. Records that share the rebound region and landing quarter now have the same calculation. The 987 rows require 447 distinct evaluations.
2. **Intersect the movement allowances.** From both ends, intersect the possible speed and facing on each update. Allow a speed change in [−2.86, +0.16], every compatible trig-table bin and 0.002 coordinate tolerance on each quarter. After the switch, facing has already reached the target band, yaw −23632 to −23201. The landing can be anywhere in X 1489–1512, Z −2788 to −2765, speed +288.390625 to +292.
3. **Work backward from 1541.** The [wall preimage code](pin_turn_geometry.cpp) encloses the possible inputs to each query. Keep the entire no-contact box too. Stop at the first possible positive-X wall in reverse, or sooner if the box is wide. All later queries are therefore incapable of helping eastward. The CSV gives the number of earlier queries still needing a check as `cut_length`.
4. **Work forward from the rebound.** Until the first east-facing contact, allow every non-eastward push in the mesh’s order. Each wall in the same query sees the same original point. Record each possible location of that first east-facing contact. If none occurs before the backward cut, the net help is at most zero.
5. **Bound repeated contacts.** From each possible first contact, enclose the motion without further wall displacement. Before each later query add one combined allowance of [−1, +252] X and [−595, +1] Z for wall corrections since the first contact. This only assumes bounds through the preceding query. The calculation checks the current query again, including any simultaneous hits at the very first contact. Only groups A, B and C can occur. All candidate hits are at zero-based queries 104–192 inclusive. There are ten queries per full movement, two at the start and two for each quarter. A group can occur at most once per query, with up to two faces.

## Why the same wall cannot contribute indefinitely

Each push carries Mario farther along the wall’s normal. To receive another large correction from that wall, some other movement would have to carry him back. Track the position along each pair’s common normal, using the following plane approximations.

| Group | X coefficient | Z coefficient | Offset | Total adverse movement allowed in the group proof |
| --- | ---: | ---: | ---: | ---: |
| A | 0.639868 | −0.768485 | −1450.748 | 6 |
| B | 0.350565 | −0.936538 | 302.179 | 1 |
| C | 0.104847 | −0.994488 | 1364.845 | 1 |

Between the first and last possible hit of each group, the calculator adds up the worst movement against its normal, ignoring all movement that helps. The result is at most 4.4634 for A and below 0.001 for B and C. The allowances above also cover adverse rounding in the other groups’ pushes. Each of those two groups contributes at worst 0.002 times the sum of the absolute projection coefficients per query, over at most 100 queries.

For a group, write `K` for the sum of the nonnegative radial corrections and `D` for the allowance in the table. The local projection bound is `0.999 K ≤ 200.5 + D`. The two triangles at a query share the measured position. Even on the last contact, a larger last push requires a smaller signed distance before the push. Summing the increases in signed distance accounts for repeat contacts without assuming a single hit. The upper bounds per pair are as follows.

| Group | East movement at most | South movement at most |
| --- | --- | --- |
| A | 0.640 K + 0.2 | 0.769 K + 0.2 |
| B | 0.351 K + 0.2 | 0.937 K + 0.2 |
| C | 0.105 K + 0.2 | 0.995 K + 0.2 |

Together these allow less than 225 east and 550 south in the three groups. Even granting the full 0.2 rounding allowance per pair in the opposite direction gives at most 0.6 west or north. These bounds stay inside the previous-query allowance, closing the induction. The argument applies to any prefix of the contact sequence. The later reverse part only promises no additional eastward help. The CSV’s south bound covers the three groups, not all other movement.

## Evidence and limits

[LatePush.v](../../proofs/LatePush.v) checks both generated meshes. The `measure` and `single` lemmas bound the binary32 plane expression and coordinate writes. `telescope` adds repeated contacts. `bootstrap` proves that every prefix stays inside the assumed correction box if the calculator's per-query conditions hold. `conclusion` gives the universal X ceiling of 224.869. It also proves a 249.163 minimum miss given one more fact from the calculator. Every timing with group C needs at least 931.851 east. The others can use only groups A and B, for at most 203.490.

The interval calculator supplies the time windows, ordinary movement and position bounds, wall lists, adverse movement and split between the two searches. Its query bounds keep the running coordinates within ±8000 during the grouped pushes. Each cell contains each face at most once. The program checks both the ranges and the conditional split used in the proof. The alternate table is a numerical sensitivity test, not a Wii VC gameplay replay. Its six wall planes satisfy the same coefficient envelopes in the calculator.

The result assumes the [late transfer model](late1541.md) on static geometry. It starts after the spent bounce, has ordinary uninterrupted steering through timer 30, switches into ordinary freefall on 31, preserves facing during freefall and has no other action transition, lost quarter or height change before touching 1541. Allowing an intermediate action, a canceled step, a distinct first rebound or a different final heading or speed requires a different search.

A [separate steering check](lateproj.md) finds a stronger eastward requirement of 593.156 when a single stick must supply speed gain and turning together. The exclusion here uses only 452.653 and is independent of that refinement.

## Reproduction

Use Ubuntu-24.04 in the PSS proof directory after [the timing checks](late1541.md#reproduction) and [alternate table preparation](lift41cast.md#reproduction). Keep assertions enabled.

```sh
set -e
p=$PWD
src=$p/instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  "$src/latepush.cpp" -o build/latepush
(cd ../../../build/pss-tyler/corner-study && "$p/build/latepush" \
  "$src" "$p/build/spent1541check.log") > build/latepush.csv
(cd build/lift41cast && ../latepush "$src" ../spent1541check.log) > build/latepush-alt.csv
cmp build/latepush.csv "$src/latepush.csv"
cmp build/latepush-alt.csv "$src/latepush.csv"
```

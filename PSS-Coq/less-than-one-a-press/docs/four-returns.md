# Can four immediate relaunches from the arch reach the box-star approach?

**None of the 93 combinations produces a four-reset chain from the archived arch departures under the ordinary movement conditions below.** Even four lossless ground movements fall short. Letting the fast starts gain speed on the ground still leaves a gap in position. The strongest new result concerns the fourth landing. In all nine cases that get that far, Mario cannot reach the required takeoff in one grounded movement.

This is a result about a particular approach to the [prepared 1541 and 1220 finishes](reset-chain.md). The full controller-only box star remains open. A departure in this calculation means Mario has just gone airborne in butt slide with zero lift and a fresh timer. A cycle runs until he lands and leaves the ground again during the very next grounded movement. He can rebound once during the flight. The rebound itself does not restart the timer.

## Where the 93 went

We started from the [93 rows](../instrumentation/fast-reset/four_returns.csv) previously marked `measured_rates_4=open`. A row identifies a final rebound surface, the age at rebound, the number of complete movements after it and the quarter of the final landing. The four resets all occur **before** that final flight. Counts are combinations of these properties, not distinct controller runs.

| Cases | What fails for the 1,826 fast arch starts |
| ---: | --- |
| 2 | Both cases on 1256 with first rebound on update 2 and 21 complete movements after it lack a last support matching the takeoff box. The backward search stops here. |
| 82 | The first landing needs Y at least −2091.725. The recorded fast arch departures allow at most −2170, even after granting the highest possible lift from a compatible first bounce. Mario is at least 78.275 units too low. |
| 9 | The fourth landing ends at Z ≤ 563. Launch requires Z ≥ 851.15234375. The final positive-speed slide reaches at most Z 819, even allowing the static wall pushes in this region. |

These are **separate ways of failing**, assigned in order. The other 276 slower starts have at most +143.043 speed. Even allowing +100 net from the four ground movements and 142 ideal air controls would only give +264.769. The geometry verdict for the fast starts does not rely on a universal +100 ground gain cap for the slower ones.

## Why the last nine fail

All nine need to rebound on their first air update after the fourth launch. Each rebound floor allows three quarters for the eventual landing on 1541 or 1220. The [72 tighter boxes](../instrumentation/fast-reset/four_arch.csv) come from intersecting the first-flight height at each elapsed time with the backward calculation. Heights, positions and speeds are bounds. No chain of highlighted points has been played.

| Rebound | Fourth landing Z | Fourth takeoff Z, rounded outward | Shortest missing Z after reaching 819 | Earlier air controls at most | Net ground gain needed, rounded down |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1241 | 370–563 | 935.312–1042 | 116.3125 | 82 | +8.602 |
| 1242 | 279–563 | 851.152–1042 | 32.15234375 | 83 | +8.449 |
| 1247 | 434–563 | 950.429–1106 | 131.4296875 | 80 | +8.908 |

The reason is the direction of travel. [FourBridge.v](../proofs/FourBridge.v) uses the 22 air controls through the landing and the final speed ceiling of +293 to put takeoff speed below +356. If the Z component exceeded +255, it would be greater than the magnitude of X. In this branch `atan2s(z,x)` gives a slide yaw within 8192 units of zero. Mario has to face between −35014 and −30917 at release. The resulting angle would make the slide speed negative in `update_sliding_angle`.

The proof checks the JP and US angle table bounds and uses the slide components **before** the late cap. With Z velocity at most +255, each Float32 quarter adds at most 64 to Z. We allow all four quarters. The [static wall calculation](../instrumentation/fast-reset/arch4bridge.cpp) confirms that neither wall query can raise Z above 563 from below, or add positive Z from 563 through 819. It covers all map X and body Y from −1764 through −1124. The fourth landing lies between −1460 and −1365, and three supporting quarters allow another −300 to +240 before takeoff. Thus the same upper limit holds with wall corrections.

A preliminary test that looked only at the last takeoff left room for the post near Z 1715 to help on 1247. The preceding landing puts Mario too far away to use that post. This is why the new calculation carries both boxes together.

### Example of a broken chain

Here is the 1247 case with eventual landing on quarter one, rounded outward to whole units. Read the last two rows together. The required takeoff is beyond reach even from the farthest end of the landing box. Earlier rows are necessary ranges before that last test. No individual point in them is guaranteed to work. The last column counts airborne controls across the four flights. Mario’s action timer restarts at each takeoff.

| Reset | Phase | X | Y | Z | Elapsed air controls |
| ---: | --- | --- | --- | --- | ---: |
| 1 | landing | 211 to 2257 | −2496 to −2169 | −6923 to −4513 | 18 to 43 |
| 1 | takeoff | 495 to 2728 | −2256 to −2042 | −6974 to −4025 | 18 to 43 |
| 2 | landing | 1337 to 2379 | −2092 to −1878 | −4250 to −2106 | 19 to 59 |
| 2 | takeoff | 1195 to 2634 | −1970 to −1836 | −3953 to −1464 | 19 to 59 |
| 3 | landing | 1455 to 2276 | −1806 to −1706 | −1478 to −1235 | 21 to 70 |
| 3 | takeoff | 1107 to 2604 | −1566 to −1483 | −1272 to −801 | 21 to 70 |
| 4 | landing | 1775 to 2276 | −1402 to −1365 | 434 to 563 | 23 to 80 |
| 4 | takeoff | 2271 to 2372 | −1234 to −1227 | 950 to 1106 | 23 to 80 |

## Two more conditions proved in Rocq

1. **At least one grounded movement has to climb more than 27 units.** [FourRise.v](../proofs/FourRise.v) checks the flat rebound surfaces in both JP and US. From Y at most −1828.660, if every landing-to-takeoff gain is at most 27, the four takeoffs are at most −1673.660, −1565.660, −1457.660 and −1270.875. The lowest target starts at −1268.375. Even with unrestricted horizontal speed this misses by 2.5. Taking off on quarter one all four times cannot work, since each such takeoff retains the preceding landing height.
2. **The four grounded movements have to add more than +1.422 net speed.** [FourReturns.v](../proofs/FourReturns.v) allows arbitrary heading changes on the ground. It combines the same air controls for time, climb, steering and speed. The starting speed is at most +273.630. The target landing needs at least +290, facing −23728 through −22689 modulo 65536. The proof covers five larger regions enclosing the 93 rows. It places no measured cap on the four ground gains.

The ordinary cycles use the vertical movement and rounding bounds of [ResetChain](../proofs/ResetChain.v). Air speed uses the positive 36–512 branch of [RorySteering](../proofs/RorySteering.v). The geometry, the recorded post starts and the mapping into the five regions are calculator inputs to these theorems. Rocq does not certify an exhaustive search over the game or every controller history.

| Rows | Lowest takeoff Y | Max air updates in four cycles | Max updates to rebound | Max later controls including landing | Least turn after rebound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 39 | −1268.375 | 109 | 4 | 22 | 7702 |
| 22 | −1225.478 | 106 | 6 | 24 | 7192 |
| 7 | −1225.478 | 106 | 8 | 25 | 7194 |
| 15 | −931.843 | 92 | 6 | 29 | 10270 |
| 10 | −797.403 | 86 | 4 | 30 | 6687 |

For a cycle with height change H and t air controls, both H + 20t ≤ 689 and H + 22.5t ≤ 752.5 hold. Partial movements count once. Each ordinary air control can add at most 0.153. After the final rebound, [Rebound14.price](../proofs/Rebound14.v) gives a second bound. Over n controls with a turn of d yaw units, the gain cannot exceed 0.392n − 7d/4096. We use the smaller allowance and count the final landing control. The estimate even lets Mario take the shortest turn through gaps in the permitted headings.

For example, the two closest cases before checking the approach from the posts rebound on **1242 at update 8**. They need at least 7194 yaw units in the remaining 25 controls. The final takeoff needs about +291.270434. The original height schedule allowed 106 earlier air controls. The actual support boxes allow at most 88, giving at most +287.093426 with lossless ground movements. That leaves over +4.177 to gain. The fast arch approach also misses the required first landing height.

## How the boxes were joined

The [calculator](../instrumentation/fast-reset/four_returns.py) reads the existing finish table. It intersects each release interval with the position and yaw bounds of the prior ordinary-entry test. The four key fields in all the CSVs are `landing_q`, `bounce_update`, `subsequent_moves` and `floor`. The last field names the **first rebound of the final flight**, not any of the previous four landing surfaces.

* [Ground geometry](../instrumentation/fast-reset/arch4.cpp) encloses integer floor queries in 64-unit tiles and includes fractional positions between queries. There are 33,702 nonempty tiles on 465 live static floors. Death planes can sit below a takeoff but do not count as live supports. We allow 1,064,948 possible directed quarter transitions with X and Z component travel up to 100 per quarter, body and wall corrections and a support change of −100 to +80. Zero to three supported quarters can precede the one that leaves the ground. An 8-unit floor grid tests the necessary drop of more than 100.
* [Earlier flights](../instrumentation/fast-reset/arch4air.cpp) use 1,826 departures at +250 or faster from the two post archives. The first body poll runs at the recorded coordinates before grouping. Every six movements, split the unwrapped heading into bins of width 1536 and bound each intervening heading from both ends, allowing 513 per air control. The 285,120 quarter boxes through movement 24 are allowed to miss intervening contacts. They first overlap a possible live contact at movement 18. Even a compatible first bounce plus 195 lift and 81 for rounding and the landing snap leaves the landing at or below −2170. Without a bounce, the ceiling is −2353.2407. The right post alone gives at most −2499. If the first contact waits until movement 25, the vertical ceiling including both snaps is below −2549.
* The [728 primary boxes](../instrumentation/fast-reset/four_cuboids.csv) keep a landing and a takeoff for each of the four resets in 91 rows. The two empty final-support intersections are recorded in the summary only. Compute height and travel time both forward and backward. Count partial movements once. Keep possible supporting tiles, require overlap of successive ground movements and compare incoming and required speeds at the **same elapsed and remaining times**. The 72 additional boxes constrain the first flight by its actual height ceiling at each duration.
* The summary preserves the original and reduced air budgets. The speed comparison uses the earlier measured upper change of −0.229 for each landing at +250 or above. If a landing is slower, even restarting there with all 108 air controls and four gains of +1.966 would fall short of the cheapest final launch. The lossless comparison allows zero net change. The new first-landing and last-movement checks for the fast starts operate separately from these measured rates.

In the cuboid files, the coordinate and yaw columns are outer limits. The launch uses airborne butt slide, zero vertical speed, reset timer and unused rebound. The preceding landing has just entered grounded butt slide. An unrestricted earlier heading is represented by the full signed range. Unwrapped final headings are interchangeable modulo 65536. A landing and takeoff can use different supports. The speed columns `forward_max` and `backward_min` can come from different durations. Use `measured_gap_same_time` and `lossless_gap_same_time` for the actual deficits. Blank summary fields indicate a branch already stopped or did not need the tighter test.

This is a rejection test. Between earlier launches and landings the calculator allows arbitrary horizontal transfers where it has no tighter enclosure. It also relaxes support order, some collision correlations, exact earlier yaw, headroom and early timer expiry. A surviving hull would still need a real trajectory. Of the 906 recorded immediate relaunches, the highest exit Y was −2510.162. Even the broad first takeoff requires Y at least −2255.726. The tables do not splice recordings.

## Scope and next useful test

The calculator uses the PSS static mesh, ordinary complete movement through each quarter before contact, no wind, no canceled landing or graphical position restoration, zero-lift fresh slides, and the same controller history with inherited A. It allows at most 2048 air quarters per cycle and up to 80 units per upward snap. The proof of the last movement assumes the positive sign branch of `update_sliding_angle`, its dominant-Z angle lookup, unchanged pre-cap velocity for the grounded movement, components in [−512,512], valid coordinates and floor normals, and the wall condition checked by the calculator. The air model requires the ordinary control and rounding conditions of the named proofs. The calculator uses the archived JP geometry and recorded starts. The arithmetic and the indicated table and mesh lemmas cover both JP and US.

The [alternative landing check](fourth-landing.md) now grants an additional controlled movement before launch four. That recovers 17 candidate schedules at the height check. All 17 still fall short in Z. Of the original nine, three fail at the final support and six pass above the rebound surface. A prepared backward freefall really does allow the extra movement and a fresh launch, but it carries the wrong speed sign. Other departures, different numbers of resets and different finish regions remain open.

## Reproduction

From the PSS project directory, Python 3 with NumPy can check the committed projections. This check does not rebuild the mesh.

```sh
python3 -B instrumentation/fast-reset/finish_chain.py
python3 -B instrumentation/fast-reset/four_returns.py --portable
```

With the original [launch archives](relaunch.md) and surface table in the workspace, rebuild the three geometry inputs in Ubuntu-24.04. The Python check can also run in the Windows project directory. It compares each regenerated CSV by default. Use `--write` only to refresh the tracked tables.

```sh
set -e
b="$PWD/build"
for name in arch4 arch4air arch4bridge
do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "instrumentation/fast-reset/$name.cpp" -o "$b/$name"
done
(
  cd ../../../build/pss-tyler/corner-study
  "$b/arch4" 64 > "$b/arch4mesh.csv"
  "$b/arch4air" ../rory890/arch-launches "$b/relaunch_jp_right.txt" > "$b/arch4air.csv"
  "$b/arch4bridge" > "$b/arch4bridge.csv"
)
python3 -B instrumentation/fast-reset/four_returns.py
```

The selected Ubuntu PSS discipline audit passed with 182 of 182 modules connected. The main boundary uses six allowed foundations and each of the three new statements uses four. The original table and regenerated cuboids also passed their separate comparisons. No new emulator tests were used.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.FourReturns four_returns_checked \
  PSS.Proofs.FourRise four_rise_checked \
  PSS.Proofs.FourBridge four_bridge_checked
```

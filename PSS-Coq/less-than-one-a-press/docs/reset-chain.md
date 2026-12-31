# Which launches can still lead to the box star?

**There is no continuous controller-only pickup in the records checked here.** We started at the pickup and worked back through the last launch, the landing that resets Mario's timer, the first rebound and its takeoff. The decisive check for the [turn on 1591](turn-1591.md) is height. Even perfect steering cannot make that road the last ordinary takeoff into the 15 landing cells on this schedule. A further reset or a different ending would change the question.

## What counts as a connection

A position alone is insufficient. Keep X, Y and Z, the action, signed speed, velocity, facing, stored slide yaw, vertical velocity, timer, used bounce, A history and the point in the update together. Distinguish the first contact quarter from the landing quarter. A landing can start a new action, while a rebound in the same action leaves the clock running. A row of bounds permits testing for a possible connection. It can contain impossible combinations and holes.

The [pickup table](../instrumentation/fast-reset/finish_targets.csv) records separate prepared JP continuations with inherited A. Each must break the box, produce its child and pick up that star. Changing the Z press by −8 through +8 updates with the other inputs fixed gave one winning offset, zero, on each of nine lines. This checks timing on those lines only.

| Ending | Supplied starts | What worked |
| --- | ---: | --- |
| First bounce already spent on 1599, 1601, 1602 or 1606 | 6 | Land on 1541 or 1220, leave immediately with a fresh timer and unused bounce, rebound on 1585, enter freefall, press Z on update 66. Box on 70, child on 79 and pickup on 182. |
| Freefall at Rory Coughlan’s corner | 2 | Same late pickup timing. These starts have a different incoming action and need a separate entry test. |
| Two resets near nim’s T11 | 1 | The higher line through 1510 and 1033 takes the star on update 174. |

The first eight enter [BBMaths’s sufficient inner cuboid](box-star.md) before Z. Its X range is [−6467.7314453125, −6302.2685546875], Y is [−4424, −4370) and Z is [5687.2685546875, 5852.7314453125]. T11 works at (−6487, −4280.146973, 5750.198730), outside that cuboid in both X and Y. Using the low cuboid as a mandatory condition would discard a real ending. The [offline cuboid calculator](t11-cuboids.html#other) lists the nine comparison points and the [seven movement boxes at T11](twin-cuboids.md).

### How tightly do we need to match 1585?

From each of the [15 working cells](aim-boxes.md), use that floor's recorded landing context with +291.264740 speed and stored slide yaw +32573. Test the four corners and the rounded center at the original facing. At the center also test all 16 facings from −23216 through −23201 within the same trigonometric bin, counting the original center once.

All **300 distinct supplied JP tests** collected. Only **32 of the original 75 corner and center tests** matched the original 1585 rebound exactly. Four distinct rebound motions worked. This is why we retain the landing cells instead of insisting on one exact 1585 vector. The earlier 495,296,512 position pairs concerned a relative-stick calculation through the rebound. The 300 JP examples check the entire ending on a sample. Neither establishes controller access to the cells with the required action.

## Two backward searches

### The original arrival at +292.614746

The [narrow table](../instrumentation/fast-reset/finish_groups.csv) tracks first rebound floor, age and remaining movements for the [pre-landing target](airlead.md). X is 1588–1593, Y is −1919.165771 to −1904.806030 and Z is −2696 to −2694. Mario is in airborne butt slide at −75 vertical velocity with his first bounce spent, facing −23728 through −23721.

* Of 51 groups, 19 survive the displacement check and 13 survive the joint speed, heading and position check. Those 13 cover 367,186 candidate floor queries before earlier support tests.
* Of the 19, 18 fail ordinary supported entry. On [1597](supported-1597.md), all 449 remaining cells fail the uninterrupted continuation by quarter three of the seventh movement. This closes the ordinary entry in this model. See [the alternative actions](deep-1599.md) for examples that start below the road.
* A fresh downhill slide below the floor has 24 candidate source slopes. The [body push calculation](../instrumentation/fast-reset/lowpoll.cpp) covered 3,050,428 face and query pairs. There were 75 candidates for a last push, zero after requiring the previous static floor snap. This check concerns depths over 0.25 through 79.03 units. Shallower entries, an already active slide or a different way of getting below the floor remain separate.

### All four landing quarters at +290 through +293

The [wider calculator](../instrumentation/fast-reset/resetclock.cpp) no longer fixes the old position one movement before landing. Start at a box enclosing all 15 cells on 1541 and 1220. X is [1470, 1477], Y is [−1943, −1942] on the road and Z is [−2789, −2783]. Grant facing −23728 through −22689, positive speed +290 through +293 and vertical velocity −75 for the final air movement. This includes states for which we have no successful ending. Keep all four possible landing quarters. Allow up to 80 units from the pre-snap Y to the road.

Use an ordinary airborne butt slide with zero lift at the last launch, one bounce and no further change of action before landing. Allow static wall pushes and require complete quarter steps until contact. Let **j** be the update of the first bounce, **n** the complete movements that follow it and **q** the landing quarter. The timer before the landing movement is j + n. The bounce can happen on a different quarter from q.

| Test | Remaining |
| --- | ---: |
| Clock and −75 vertical velocity | 65 pairs of j and n, 260 cases with q |
| At least one possible rebound floor | 186 cases |
| Split across individual floors | 830 floor and timing combinations |
| Charge speed and steering to the same stick and check horizontal travel | 250 combinations over 22 floors and 81 timings |

The [clock table](../instrumentation/fast-reset/resetclock.csv) keeps even the empty timings. The [floor table](../instrumentation/fast-reset/resetfaces.csv) keeps the 580 combinations with no surviving heading interval. This pass uses 96-unit position tiles, 512-unit heading bins and five oblique displacement bounds. The six supplied post-bounce continuations survive through this point. Three use the same 1601 start. They do not test the earlier launch.

### Test the entry into the first rebound

The [takeoff calculator](../instrumentation/fast-reset/resetentry.cpp) goes back another step from each of those 250 rebound regions. Take 128-unit position tiles and split the allowed heading intervals into pieces at most 2,048 units wide. For each piece, try all four first-contact quarters, undoing the static pushes, horizontal travel and gravity. Reject a start if it must already have touched down earlier, cannot clear the 100-unit drop threshold or lacks a compatible previous support within one vertical unit. The last ground displacement can be up to 100 units per axis before wall effects. A start more than a unit below its support or an action that does not need this drop must be checked separately.

The [entry table](../instrumentation/fast-reset/resetentry.csv) counts subdivisions, so its counts are not numbers of trajectories. The low four bits of each mask correspond to quarters one through four. The [combined table](../instrumentation/fast-reset/finish_chain.csv) spells out the quarters and carries the previous launch position and facing ranges next to the rebound ranges. Bounds labeled `cached` cover only the portion inside the positive X and Z grid. A case that leaves the grid remains unresolved. Heading intervals can extend outside the signed 16-bit range and wrap by 65,536.

With 8-unit floor tiles and 64-unit prior-support tiles, 27 of 250 combinations fail, including all those on 1268 and 1269 and the exact timing for the supplied 1602 finish. The other 223 cover 20 floors. In landing quarter order, the totals fall from 77, 75, 60 and 38 to 67, 65, 54 and 37. No row needed the out-of-grid exception. A prepared JP ending starting **after** the first rebound can still work when ordinary entry **before** that rebound fails.

## Why the 1591 turn no longer decides the route

The last-launch result is in [ResetChain.v](../proofs/ResetChain.v), connected to [MainTheorem](../proofs/MainTheorem.v). The horizontal calculator checks the fourth preceding floor poll against the [gap](late-1541.md), in eight overlapping pre-snap height ranges for each landing quarter. At that poll every admissible static floor is more than 500 below Mario. Remaining in airborne butt slide therefore requires the timer test to pass. This argument assumes the timer has not wrapped. With at least four complete movements after the rebound, **j + n ≤ 33**. The −75 landing in the wide search needs at least 20. The theorem also allows short arcs under a separate fifth-poll hypothesis.

Given that poll condition and the ordinary vertical motion in the theorem, Rocq bounds total descent by 1,695 units before the small binary32 allowance. The rebound floor can raise Mario at contact. It cannot help him descend further. For a landing within the 15 cuboids the last launch must be strictly below the following heights.

| Landing quarter | Highest allowed launch Y, strict |
| ---: | ---: |
| 1 | −303.00 |
| 2 | −284.25 |
| 3 | −265.50 |
| 4 | −246.75 |

At or above −321.75 the only remaining long schedule has j = 1 and n = 32. On both JP and US, the proof bounds every floor query on 1591 and 1592 from below by −245.125. Even starting one unit below either surface gives Y ≥ −246.125. That misses the most generous ceiling by at least **0.625 units**.

This rules out the last ordinary launch from either surface under the stated hypotheses, at **every heading**. The +29456 turn can still lead to a different ending, a different action or an intervening reset. The Rocq theorem checks the clock implication, vertical bounds, floor heights and incompatibility. Coverage of the earlier horizontal polls and the controller histories belongs to the calculator and replays.

## Compare to controller starts

The [forward table](../instrumentation/fast-reset/finish_charge.csv) uses 2,102 arch departures and 906 immediate relaunches across 14 landing floors with inherited A. A second, overlapping archive has 185 distinct launch input prefixes, 160 held and 25 released. Counts from the two archives must stay separate. The A-released comparison uses the same numerical target without assuming the same pickup.

* The fastest recorded airborne butt slide at takeoff was +273.629. With at most 34 air updates including the landing and an optimistic gain of 0.153 each, +290 requires **at least +284.798** at takeoff. The earlier narrow target requires +287.566 before the last 33 complete movements.
* The highest recorded launch was Y −1828.662. Even before the ordinary support test, every remaining wide case needs Y at least −1324.11. A separate set of 22 controller-confirmed drops from 982 reaches up to +304.384 in freefall. The action and height do not match.
* No archived takeoff directly enters either search. This comparison does not exclude a new charge, a different sequence of actions or a new reset chain.

Rocq also bounds an ordinary sequence of immediate relaunches. Even granting 80 units at the first rebound, the landing and up to three more grounded snaps, each cycle gains **at most 404 units**. The bound gives the flight three units of net upward motion and allows for binary32 rounding. It assumes ordinary vertical motion with zero initial lift, the stated snap limits, finite Y between −8100 and +8100 at each air addition, at most 2,048 air quarters per cycle and no other source of height. The bound is additive over cycles. It makes no claim that Mario can arrange those snaps.

| Recorded inherited-A start | Extra cycles needed for the wider 250 cases | Extra cycles needed for the narrow 13 |
| --- | ---: | ---: |
| Upper arch posts | ≥2 | ≥4 |
| After a recorded arch relaunch | ≥3 | ≥5 |
| Recorded airborne launches from 982 | ≥7 | ≥8 |

These are optimistic lower bounds based on height alone. The cost of keeping speed and steering during the earlier cycles can only make the task harder.

## How many airborne updates can those resets buy?

The highest post start is at −1828.662476. After the ordinary support test the lowest remaining launch is at least −1268.375. Mario needs **over 560 units of net height gain** even before we require a compatible X, Z or heading.

For one cycle, let G be the height difference from takeoff to takeoff, and let T count air movements including the update that lands. With the same five generous snap allowances, the [Rocq bounds](../proofs/ResetChain.v) are G + 16T ≤ 600 and G + 20T ≤ 689. Adding these over two or three cycles gives simple tests.

* Two cycles with 40 air updates can gain at most 560 units. Mario has at most **39** updates if he has to gain more.
* Three cycles with 76 air updates can gain at most 547 units. This leaves **75** updates at most.

The [calculator](../instrumentation/fast-reset/finish_chain.py) also works this out for each launch region separately. It maximizes the height gain for each air duration and combines those maxima over two, three and four cycles. It then gives every airborne control up to +0.153 speed and compares the required net speed from the ground controls. The heading, the position between resets and the geometry of each snap are free in this estimate.

Why +0.153? The earlier position filters and the narrow archive table grant +0.16. The stronger intermediate lemma [RorySteering.speed_estimate](../proofs/RorySteering.v) bounds the gain by −1.347 + 1.5 × cosine × stick magnitude. The product is at most one for a normalized stick. This uses the same positive speed range from 36 to 512 and the ordinary airborne update. The tighter number is still an upper bound, even for an ideal stick.

| Additional cycles from the arch | Regions passing altitude | Best required net speed change on the ground | Regions still possible at the measured rates |
| ---: | ---: | ---: | ---: |
| 2 | 68 | +5.660575 | 0 |
| 3 | 118 | +0.152575 | 0 |
| 4 | 223 | −4.896425 | 93 |

**Follow-up.** These 93 rows passed the initial comparison. The [four-cycle calculation](four-returns.md) now charges for the final turn and checks the preceding landings and takeoffs together. All 93 fail under the measured rates, even if ground losses are removed.

The last column is a **comparison with recordings**. The largest gain from landing to the immediate launch among 906 JP examples was +1.965240. Among the 201 that landed at +250 or faster the best result was a loss of 0.229095. The comparison grants +1.966 on any reset, or −0.229 if the landing is at least +250. For a history that ever falls below +250, it even gives the last such landing the entire air and ground budget again. Positive air speed in the ordinary steering model, without a change of action within each flight or a separate speed source, is required throughout. No theorem bounds all possible grounded accelerations by the recorded maxima.

**Even lossless ground updates fall short with three resets.** Granting the old +0.16 would leave 14 combinations on 1241, 1242, 1246 and 1247. At +0.153 even the best two have only 73 earlier air updates and 33 in the final flight. Starting at +273.629425, 106 ideal air controls reach at most +289.847425. Mario must gain the rest on the ground or find a different movement. The column `loose_gain_needed_3` retains the old comparison for reproducibility.

I halved the position and facing widths for those [14 regions](../instrumentation/fast-reset/resetentry14.csv) to 64 and 1,024 respectively. All four first-contact quarters survive in each region. The final takeoff Y must be between −1225.478 and −1115.935, which calls for over 603 units of climbing from the posts. These ranges still have holes. Two of the 14 rows have the smallest required improvement. Both rebound on **1242 at update 8** and have 24 full movements before landing on quarter one or two.

The table columns ending in `_2`, `_3` and `_4` refer to these additional cycles before the final launch. Blank fields mean the ordinary support or height screen already rejected the case. The original `min_resets` columns use the less restrictive pre-support height bounds. For a tighter comparison use the intersection of the cached takeoff interval and the launch interval in that row.

## What happened to the 93 cases

Even allowing extra speed, the ordinary approach from the fast archived starts has two empty support intersections and 82 first landings that are too low. The remaining nine would have to travel at least 288.152 units in Z during the last grounded movement. The [proof and wall calculation](four-returns.md#why-the-last-nine-fail) limit their progress to 256 from the most favorable starting Z. A different position after landing or a further controlled movement could change the result.

## Reproduce the checks

The final selected audit passed with all 179 modules connected and six allowed foundations on each of the three checked statements. An earlier combined assumptions check ran out of memory. Removing two module aliases and referencing the same lemmas directly fixed it under the existing memory limit. The audit covers the proofs, while the C++ enclosures, archive comparisons and JP observations are separate checks.

Both reported entry calculations use 64-unit tiles for the previous support and 8-unit tiles for the current floor. An extra run with 8-unit tiles for both was stopped after 31 minutes without a result. No conclusion depends on that run. To repeat the optional calculation, use 1 instead of 8 as the last argument to the first `resetentry` command and write to a separate output file.

From this PSS project directory, the portable join needs Python 3 and the committed tables. It checks that each successful spent-bounce example remains inside its first-rebound bounds and that the archives fall short.

```sh
python3 -B instrumentation/fast-reset/finish_chain.py
```

For a new calculation use the existing Ubuntu-24.04 PSS geometry and launch archives. The narrow pass uses the logs and binaries from [AirLead](airlead.md), [1597](supported-1597.md), [the low starts](deep-1599.md) and [1591](edge-1591.md). The forward inputs are from [immediate relaunches](relaunch.md) including both posts, [timer routes](timer-routes.md) and the recorded floor-982 drops. Run the following from this PSS project in Ubuntu-24.04.

```sh
set -e
b="$PWD/build"
python3 -B instrumentation/fast-reset/finish_chain.py --refine-input > "$b/support14-in.csv"
for name in resetclock resetentry
do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "instrumentation/fast-reset/$name.cpp" -o "build/$name"
done
(
  cd ../../../build/pss-tyler/corner-study
  export OMP_NUM_THREADS=4
  "$b/resetclock" "$b/resetfaces.csv" > "$b/resetclock.csv"
  "$b/resetentry" "$b/resetfaces.csv" 128 2048 8 > "$b/resetentry.csv"
  "$b/resetentry" "$b/support14-in.csv" 64 1024 8 > "$b/resetentry14.csv"
)
for name in resetclock resetfaces resetentry resetentry14
do
  cmp "$b/$name.csv" "instrumentation/fast-reset/$name.csv"
done
python3 -B instrumentation/fast-reset/finish_groups.py --check
python3 -B instrumentation/fast-reset/finish_charge.py --check
python3 -B instrumentation/fast-reset/finish_chain.py
```

From the Windows workspace root, replay the prepared JP controls with the existing Wafel runtime. The output distinguishes each supplied stage from the controller archives.

```powershell
$base = 'reference-sm64-wmotr-abc-proof'
$src = "$base/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$py = "$base/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $py -B "$src/finish_targets.py"
```

The Python generators accept `--write` to update their respective tracked CSVs intentionally. In Ubuntu, run the PSS proof pipeline from this project.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.AirLead air_lead_checked \
  PSS.Proofs.ResetChain reset_chain_checked
```

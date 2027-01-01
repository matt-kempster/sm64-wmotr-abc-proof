# How high does the return climb go?

**The [two new western climbs](west-rhythm.md) now reach Y −3906.934082 with controller inputs.** This is 680.065918 units above the room floor. The older east butt-slide climb gains 640.460 units. The stomach slide starts a little lower and gains 641.703 to reach the same peak. The earlier west-wall line turns back 85.232 units lower. An upper bound for the ordinary two-stretch east bend is Y −3939.062, less than 1.934 units above the replay. A [broader bound allowing repeated attempts](climb-barrier.md) gives Y ≤ −3864.375 under its own conditions. The [faster-slide calculation](climb-barrier.md#testing-the-ceiling-against-controller-histories) gives a separate conditional ceiling of −3877.9145. A supplied charge on 1404 outside those conditions reaches −3801.578613. The maximum across all ways of climbing is unknown.

**[How much climb is enough?](climb-thresholds.md)** With the fixed room floor as reference, the JP controller records are +680.065918 west and +646.004150 east. Varying every stick at the last reflection with four fixed follow-up pads tied both records. No variation beat them. The return analysis uses the whole pickup disk, isolates the jump-kick restriction and tests two sets of travel limits. Neither record is a universal maximum.

The more important result for collecting the waiting star is that **a few more units of height will not be enough for the same return**. The road can climb all the way to Y −3815 and remain inside the bounds used by the [return-flight exclusions](return-freefall.md). A ledge grab deserves separate attention. It uses a different floor query, and the numerical height tests work at two places on the climbs.

## Watch both controller climbs

For the separate [four prepared +799 returns](climb-thresholds.md#four-prepared-returns-from-799), see `build/pss-tyler/height799/PSS-799.mp4` in the workspace. Both the recorded peak motion and the earlier climbing motion left Mario 31 units too low at the star on each side. Those films include a one-time relocation. The two continuous climbs below do not.

The local recordings are in `build/pss-tyler/twin-climb/` at the workspace root. **PSS-East-Wall.mp4** and **PSS-West-Wall.mp4** run at 30 fps from PSS entry to four seconds past the peak. They are silent and include chapters. Open **Compare-Climbs.html** next to both files for synchronized playback. Choose **Peak** or **Closest pass** to pause on those exact frames. The files run independently if opened directly.

| Event | East wall | West wall |
| --- | --- | --- |
| Rollout breaks the box | 2:21.767 · sample 4245 | 2:21.767 · sample 4245 |
| Jump kick | 2:28.500 · 4447 | 2:29.533 · 4478 |
| Peak | 3:43.733 · 6704 | 3:57.300 · 7111 |
| Y at peak | −3940.995850 | −3906.934082 |
| Gain over the −4587 room floor | +646.004150 | +680.065918 |
| Signed speed and facing at peak | −1.457539, +25315 | +1.656872, +17225 |
| Closest pass to the charge | 3:45.367 · 6753 | 3:58.967 · 7161 |
| Signed speed and facing at closest pass | −25.707941, −29498 | +41.053883, +11306 |
| Height below the charging point | 101.842285 | 101.586426 |
| Horizontal distance from the charging point | 151.585205 | 151.596408 |

The gold speed and facing are fixed at **+333.845001 and −13916**, the [original US contact](../rail-entry/upstream-approach.md) in Kieran’s recording of nim’s T11. The arrows show facing, which can differ from the direction of travel. The gold height marker instead identifies **floor 982** at (−5741.994629, −3925.243164, −1828). These are separate locations. Each colored slot in the hits strip represents one of the last 30 updates with at least one wall push. It counts updates, so four pushes within a single update fill one slot.

On the return, the east line steers +20480 relative to slide yaw from the first movement after the peak. The west line follows slide yaw for eight movements, then steers +9728 relative to it. The [controller generator](../instrumentation/fast-reset/climb_film_inputs.py) converts each request to a raw stick using the current camera. **Both reach wall 784 on floor 1389 below the charging rail.** Neither gets onto 981 or 982 after the peak. The box star remains uncollected. These examples do not establish that a rail return is impossible.

### Recording checks

The controller histories start at the PSS window with inherited A and use no new A press. The JP emulator capture uses the project's existing level select for access. The displayed course begins at spawn. The captures reuse matching earlier gameplay and add a new east ending and the new west climb and ending. Each overlap matched image for image. Every displayed frame has an emulator observation. The X, Y, Z, signed speed, facing and action match the JP calculator from sample 34 through the end, covering **6,791 east and 7,198 west** raw polls. The first 42 frames show the entry and idle sequence. Both final 1080p files decoded in full. The rendered labels matched the expected entry or sample number on all 6,833 east and 7,240 west frames. The normal camera partly hides Mario behind the west rail near the peak. Wall pushes, floor identifiers and child star status come from the matched calculator. This is replay evidence, separate from the [four-update proof](west-rhythm.md#what-rocq-establishes).

Run `climb_film_inputs.py` in the same JP environment as [west_rhythm.py](west-rhythm.md#reproduce), with the opening export present and fresh output filenames. It creates `build/climb-film-east.csv` and `build/climb-film-west.csv` under the PSS project and replays each file once more from entry. Local capture, verification and overlay helpers live alongside the videos. The [comparison page](../instrumentation/fast-reset/Compare-Climbs.html) expects both MP4s in its directory.

## Comparing the runs

The floor numbers identify individual triangles. The game computes height at Mario’s position on the triangle. In these coordinates, a less negative Y is higher.

| Route | Action at the turn | Highest Y reached | Difference from east peak |
| --- | --- | ---: | ---: |
| East, original sample 6704 | Butt slide on 1412 | −3940.995850 | 0 |
| East, new sample 6704 | Butt slide on 1412 | −3940.995850 | 0 |
| East, sample 6709 | [Stomach slide on 1412](rail-783.md) | −3940.995850 | 0 |
| West, sample 6733 | Stomach slide on 1408 | −4026.227539 | −85.232 |
| West, samples 7111 and 7099 | [Stomach slide on 1406](west-rhythm.md) | −3906.934082 | +34.062 |
| High vertex of 1408 | Geometry only | −3890 | +50.996 |
| Earlier parallel approach along 1067 | Supplied motion, reaches 1420 | −3915.356 | +25.640 |
| Pillar return on 1393 | Supplied landing | −3057 | +883.996 |

The controller tests start with Kieran’s opening and the existing setup outside PSS. A stays down from before entry. The box breaks on 4245 and the same child star is still waiting. The new results are JP game-model replays. The original 1412 line has the [separate emulator comparison](uphill.md#crossing-onto-1412).

### East

The [new timing search](../instrumentation/fast-reset/climb_seam.py) changes the lighter input’s start from 6579 through 6604. It filters for a hit on 1067, facing +25315 on the next update, then tests 62,073 third inputs across those prefixes. It continues the cases with stored Z at most −3.5 for three more updates. Every arrival on 1412 at that poll uses the same integer floor lookup, X −5875 and Z −2620.

An uninterrupted replay from the existing opening with raw sticks (12,72), (−99,53), (−38,104), (−50,123), (−61,119), (−97,121) on 6699–6704 reached (−5875.798828, −3940.995850, −2620.285156). That is 0.127 farther along negative Z. Truncating both horizontal coordinates toward zero gives the original lookup. Rocq checks the triangle inequalities and the binary32 height at that lookup on both maps. Sample 6705 returns to 1409.

### Can the other wall sustain the same rhythm?

**Yes, up to a point.** With inherited A the continuous [east replay](../instrumentation/fast-reset/east_contact.py) climbs 646.004150 units above the room floor. On 6408–6549 it alternates 71 misses with 71 contacts on wall 784. On each miss Mario faces +15587 and there is no wall push. On contact he faces +16099. He then maintains contact along 784 and 783. The [west climb](west-rhythm.md) ultimately reaches 34.061768 higher.

Changing how long Mario holds the two sticks after 6550 gives 31 of 133 schedules retaining the wall through 6682. For each, applying an alternative stick direction for the first 0–16 movements of the turn gives 527 approaches retaining 783 through 6698. The JP calculator tries each with the recorded input or one of 64 slide-relative directions on 6699, then the original inputs through 6706. **587 of 34,255 trials tie the east record, none beat it.** Counts include repeated inputs. The trials all start from the window history.

The bend is much sharper here. The uphill direction along 1067 is yaw +30280. [An outward-rounded calculator check](../instrumentation/fast-reset/east_drift.py) starts with stored X velocity from +0.07 to +0.111 and Z from −4 to −3.998, covering the 6698 replay and all 6,395 earlier sticks that finished that update on 783. Allow missed contacts and glancing pushes that leave the ordinary velocity update unchanged. Before another reflection, an eastward uphill heading is at least +32300 on the first update and +32178 on the second. That leaves at least **1,898 yaw units** to the tangent. On the third X is westward, and on the fourth Z is downhill. This applies to the stated starting velocities, the [ordinary movement ranges](../proofs/ClimbLimit.v), floors 1409 and 1412, and an arctangent index allowance of 0.51.

The same calculation allows a first reflection on 1067 after those missed contacts while Mario is still moving uphill along the wall. For positive X, the ratio X/−Z before that reflection is less than 0.057. For nonpositive X the incoming direction points farther away from the wall. Either way the first speed-four reflection has at least +0.69 velocity into the wall, allowing 0.03 component error. Splitting that component at +1.45 and applying the [earlier interval recurrence](../instrumentation/fast-reset/glance_interval.py) rules out a third uphill reflection on that plane. After the second reflection the minimum calculated clearance beyond the contact radius exceeds 0.0228 until uphill motion ceases. The recurrence requires positive uphill motion throughout, speed at most 4.001 immediately after reflection, initial plane distance at least 49.98 after the second reflection, the stated steering, slope and rounding bounds, and no extra translations or other walls during separation.

The JP X slope contribution on 1412 is −0.276311, slightly beyond the earlier illustrative value −0.276. The new check encloses it with −0.277 and separately verifies the projected slope bounds for both triangles. The heading and reflection limits here are conditional calculator results. A different approach speed, action, wall or retreat can fall outside them.

Run `east_contact.py` and `east_drift.py` with the JP interpreter in the [west replay instructions](west-rhythm.md#reproduce) after generating the opening CSV.

### Earlier west attempts

The [follow-up on wall 785](west-bend.md) reaches Z −1833.803 on a different set of controller inputs, still on the same floor row as the original peak. The expanded road check and the wall projection sweep found no new lift.

[Inputs from 4411](../instrumentation/fast-reset/west_climb.csv) omit inherited A. The [selected observations](../instrumentation/fast-reset/west_crest.csv) show a jump kick into the opposite side, a stomach slide, then alternating contacts with walls 779 and 772. Mario reaches triangle 1408 on sample 6711. Its vertices range from Y −4034 to −3890. At sample 6731 the collision with 785 still restores speed four. The next two pushes occur at glancing angles. Speed falls to 2.575 and then 1.176. Mario slips downhill on 6734.

The [west search](../instrumentation/fast-reset/west_climb.py) uses two stomach-slide and two butt-slide entries, 11 × 10 initial steering targets and 10 × 11 pairs of alternating targets per entry. These 48,400 plans use feedback to select raw sticks. Some requests give identical inputs. Each test stops at the first nonnegative stored Z or after 32 movements. None were still climbing at the limit. All 65,536 raw sticks from the selected 6733 peak with inherited A gave a lower next position and Z velocity at least +0.2170. All 175 one-update comparisons of B, Z and C-up on 6709–6733 preserved action, facing, position, floor and slide vector.

## Bounds at the bend

[ClimbPeak.v](../proofs/ClimbPeak.v) uses two separate conditional arguments.

1. **Height.** Start after a first reflection inside X [−5874, −5872], Z [−2612, −2610] on the east approach. The quantity X − 4Z increases uphill. Each ordinary stretch has at most 30.38 units of projected travel. Allow two stretches with one intervening restoration of speed and five more units for the floor coordinate conversion. This gives X − 4Z ≤ 4642 at the queried position. Intersect this with the complete triangles 1409, 1412 and 1420. The plane height is at most −3939.187 and the binary32 estimate adds at most 0.125. This gives the −3939.062 limit.
2. **Recontact.** Use the [earlier interval calculation](../instrumentation/fast-reset/glance_interval.py) to enclose the velocity just before the second reflection. Let U point uphill along 1067 and W into the wall. The three boxes have respective upper U bounds 2.924, 1.918 and 0.922, and lower W bounds 0.571, 0.450 and 0.383. With a speed-four reflection and up to 0.03 error in W, outgoing W is at most −0.73. Starting at least 49.98 from the wall, the next four uphill movements stay outside contact even at the intermediate quarters. A fifth uphill movement is excluded under these component bounds.

The height argument assumes squared stored speed ≤16.01, lateral coefficient within ±0.05001, renormalization in [0.998, 1.002], projected gravity at most −4.6, aggregate positive error ≤0.01 before loss, friction in [0.95, 1.001] and nonnegative projected pre-reflection speed. Net projected travel can exceed that speed by at most 0.01 per update. The contact argument assumes U starts at most 4.001 and decreases by at least 0.88, with the W upper and displacement bounds in `flow` and `shift`. It reserves 0.005 for distance evaluation. These are separate local implications. Neither proves that every possible approach has these velocities, projections, surfaces and number of stretches. The calculator checks the measured travel against the resulting budgets. A temporary downhill excursion, a different starting vector, a third restoration outside the boxes, another wall or an intervening action could escape them.

## If Mario gets higher

[ClimbRoad.v](../proofs/ClimbRoad.v) checks 1,126 static faces per map. Take a projected upward support above the death plane through Y −3815, excluding the eight rail triangles below. Either it is at or below deck height or it satisfies 10Y + Z ≤ −41425. The latter is the same inequality used for [ordinary flights, kicks and rebounds](../proofs/ReturnFlight.v). This extends the previous −3938 cutoff by 123 units. The bound does not assume that the high end of the region is reachable. It gives no assurance that crossing Y −3815 would suffice to collect the star.

For a second live support at most 440 units farther along positive Z, the drop is at most 97.16 except for the previously identified [deck edge](return-freefall.md). Even with one vertical unit of error on each side this stays below 100. The ordinary ground-quarter drop cannot start a flight on this road under those conditions. The original 500-unit test still applies at Y ≤ −3938. Missing support, a death-plane query or another source of lift is a separate case.

### Ordinary airborne landing

Grant a flight from anywhere on that road, even without knowing how to start it. For movement n, allow 32n + 2 units of net displacement **on each horizontal axis**, including corrections and coordinate conversion. Initial vertical speed is zero. Use gravity four, terminal velocity −75 and no rebound or extra lift. Grant the starting height of the movement at any of its four quarters, plus 78 for floor admission and two more units of allowance.

The [calculator](../instrumentation/fast-reset/climb_boxes.py) tests 54 source triangles × 8 destinations × 11 movement times. Horizontal separation rejects 4,063 combinations, height rejects 314 and [sloping planes reject the last 375](../instrumentation/fast-reset/climb_boxes.csv). Starting at movement 12 even the highest source has lost at least 220, too low for the lowest rail. Rocq checks the separation on both maps for all movement times. The destinations are 981, 982, 983, 984, 1125, 1131, 1132 and 1133. A larger displacement, an earlier upward impulse or an intervening bounce needs a separate test.

### A ledge grab has a different height test

The freefall handler permits a ledge check. When the lower wall touches and the upper wall misses, the game can check 60 units beyond the corrected position with a query 160 above Mario. The ledge must be **more than 100 above his feet**. He must still be above the road, moving down or level and pushing against the wall. An ordinary ground slide never invokes this check.

The [ledge calculator](../instrumentation/fast-reset/climb_ledge.cpp) takes the horizontal positions on two recorded climbs, tries a half-unit into the wall and puts the feet about one unit above the road. These are geometric tests. The controller lines remain grounded. [ClimbLedge.v](../proofs/ClimbLedge.v) checks the constants in both generated handlers, the integer cells, triangle inclusion, binary32 plane heights and rounded subtraction. It does not establish the entire wall and floor selection or controller access to freefall.

| Beside sample | Wall | Road cell X, Z | Rail cell X, Z | Road Y | Rail Y | Height above road that passes the comparison |
| --- | ---: | --- | --- | ---: | ---: | --- |
| East 6698 | 783 | −5872, −2607 | 981 at −5812, −2606 | −3942.380 | −3839.244 | Greater than 0 through 3.135 |
| West 6733 | 785 | −6817, −1833 | 1133 at −6877, −1834 | −4026.228 | −3923.348 | Greater than 0 through 2.878 |

At heights of at least 3.137 and 2.880 respectively the comparison fails up to rail height. The small gaps between the reported bounds are unclassified. The two rows are specific floor cells. Moving sideways can change both heights.

**When would the east grab have to begin?** The [timing calculation](../instrumentation/fast-reset/climb_boxes.py) grants ordinary freefall directly from the original 6704 peak. Starting with zero lift and allowing 0.5 extra height, Mario can stay above this particular 1409 cell for only one full movement and one more quarter. Keeping facing +25315 and the recorded forward speed, the normal air update gives forward magnitude bounds of 2.62 and 3.78, plus sideways speed at most 10. Grant one more unit for net positive Z corrections and rounding. He can cover at most 11.9594 in Z before he gets too low. He needs **more than 12.1582** to truncate to Z −2607. This calculator result only excludes returning to the specified cell under those conditions. The earlier approach, a nearby cell, extra lift and other actions remain separate.

**[What happened before 1067?](rail-783.md)** A stomach slide reaches the same 783 cell five updates later. Both climbs stay grounded. Rocq rules out the ordinary ground drop across the 79,135-cell strip under the documented floor-selection and movement conditions. A different airborne approach to wall 784 could let Mario grab 982 directly, 303 updates before the stomach slide reaches the 783 target. The air action, rail charge and return to the child star are still missing.

## Reproduce

Use the JP environment and paths in [the climb report](uphill.md#reproduce) for the replay scripts. The default west script verifies the input and observation files. The large search and raw-stick comparison are optional.

```powershell
& $py -B instrumentation/fast-reset/west_climb.py ../../../build/pss-tyler/into1044/fast44.m64 --controls --search
& $py -B instrumentation/fast-reset/climb_seam.py ../../../build/pss-tyler/into1044/fast44.m64
& $py -B instrumentation/fast-reset/climb_boxes.py ../../../build/pss-tyler/corner-study/surfaces
```

From this PSS project in WSL, use Ubuntu-24.04 for the geometry and Ubuntu for the proof audit.

The selected audit passed with Coq 8.16.1 and CompCert 3.15. All 194 modules were connected. The main theorem had six allowed foundations and the four selected local results had four each.

```bash
g++ -std=c++17 -O2 -ffp-contract=off -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/climb_ledge.cpp -o build/climb_ledge
(cd ../../../build/pss-tyler/corner-study && \
  ../../../reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/build/climb_ledge) > build/climb_ledge.csv
OCAMLRUNPARAM=o=35 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.ClimbRoad climb_road_checked \
  PSS.Proofs.ClimbPeak climb_peak_checked PSS.Proofs.ClimbLedge climb_ledge_checked \
  PSS.Proofs.ReturnFlight return_flight_checked
```

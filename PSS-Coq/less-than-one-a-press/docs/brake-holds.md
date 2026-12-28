# Charging against two walls at a bend

**[Controller access and the upper-road crossing](../instrumentation/bend-access/README.md)** The closest new braking pass comes within 53.695 of the 840/852 vertex, moving west. The calculator excludes the ordinary fixed-direction brake into both upper holds under the documented assumptions. From 982, none of 6,051 fast braking entries had the needed heading or reached the lower supports.

**[New upper bounds](charge-maxima.md)** Under the consecutive paired lower-contact assumptions, Rocq puts the 1155/1195 hold below +383 on 1466 and below +395 on 1458 or 1467. The corresponding bounds are below +386 for 828/829 and below +399.6 for 840/852. The gap between these ceilings and the calculator runs remains open.

**A speed source on paper, with a difficult entry.** The two faces at 1155 and 1195 can push Mario back toward the road together. In the local movement calculator, 254 consecutive braking updates raised speed from +190.458420 to +378.825409. We do not have controller inputs that put Mario there in braking. We also have no pickup from the exit.

This bend is on the later road, beyond the 1021 departure. It would create a **new** takeoff. It cannot retroactively speed up the 1021 flight. The other two candidates are in the upper part of the course. All three need access checks.

## Where to look

The [wall scan](charge_sites.py) looked for the movement of one quarter-step being cancelled by two simultaneous lower-body pushes, with no upper contact. It read the 1,126 static triangles and the trigonometric tables from both game versions. It tried downhill yaw bins for 4,623 shortlisted floor and wall-pair combinations at 12 sample speeds between 140 and 600. A bin counts if some facing in it meets the strict downhill test. The scan includes angled walls. It does not claim to cover every braking mechanism or every speed.

| Wall pair | Adjacent supports in the scan | Vertex X, Z | Sample heading at +360 |
| --- | --- | --- | ---: |
| 828 and 829 | 826, 830 | −5233, 1164 | +24688 |
| 840 and 852 | 851, 855 | −5097, −4685 | +7056 |
| 1155 and 1195 | 1466, 1467 | −1940, −4136 | −25696 |

The three pairs together gave 58 modeled holds at +360. There were none at the two higher speeds sampled, 450 and 600. Those are counts of a geometric test. The old 1220 arch hold also appeared at +272.8, as a cross-check.

Here is the candidate I would test first if we can find a braking entry. The quantities below are after a completed update except for the first line, which is the supplied initial condition. The facing is −25552 throughout.

| State on 1466 | X | Y | Z | Speed |
| --- | ---: | ---: | ---: | ---: |
| Supplied before the charge | −1910.282593 | −3095.611816 | −4100.054688 | +190.458420 |
| First lower contact, quarter one | −1910.292236 | −3095.611816 | −4100.109863 | +191.200012 |
| After 254 full updates | −1896.376953 | −3095.457764 | −4083.907471 | +378.825409 |

The [local calculator](brake_hold.py) uses a single-precision speed and position update, four quarter-steps and both wall queries. Each of the first 1,016 quarters found both lower walls, no upper contact and support 1466. Reversing the wall order changed the final Z by about 0.0012 and preserved speed. On update 255 the first quarter found 1195 alone. The next quarter lost local support. The search ends there. It has no information about the continuation until that next action is modeled.

The narrow search tried a 16 by 16 grid at 0.02 spacing for each first-move speed starting at 190.5 in tenths. It stopped at 191.2, the first speed with any survivors after ten fully paired updates. Four positions survived there. This is a grid minimum for that heading and sampling convention. At a different phase a supplied +118 reached +189.934 and an upper hit ended the attempt. On the known arch this calculator reproduces 1,568 completed updates and +272.8006 from the rounded speed +74.919. The recorded arch speed was +272.8003.

## Why a slow charge stalls

Both walls examine the same proposed position in the radius-24 probe. They then add their pushes. At low speeds that leaves Mario too far back to contact both walls next quarter. He can hit them again two or more quarters later. At high speed he can hit them every quarter.

[HoldPairs](../proofs/HoldPairs.v) checks the generated JP and US normals, the directions of the two projected wall edges, the lower probe and the local grades. [HoldCadence](../proofs/HoldCadence.v) proves two conditional results.

* Two consecutive paired contacts require **more than 190 speed** on the selected 1458, 1466 and 1467 grades. The common bound for all seven listed supports is more than 188. This is the speed used for the quarter, after the action updates it.
* Suppose the gap between two paired contacts contains at least two quarters and the next gap is one quarter. Measure progress into the corner by projecting travel onto the sum of the two inward travel directions, opposite the wall normals. The last quarter must beat one of the two earlier quarters by **more than 20 projected units**, provided any other quarters in that gap make net progress into the corner. Ordinary fixed-facing motion cannot supply that increase under the checked bounds.

The paired contact model assumes the two inward edge tests, signed offsets between −24.05 and 0 relative to the vertex, and at most 0.1 projected error in the pair’s summed push. The speed test allows 0.1 extra approach. The fixed-facing comparison uses the same generated direction, nonnegative approach, speed at most 450, speeds within six units of a common upper speed, floor normal Y between 0.94 and 1, and at most one projected unit of other displacement on each compared quarter. Single-wall interventions, a large change of grade or direction, a negative net intervening movement, and entering directly at speed are separate cases. This does not rule out the bend.

## Can Mario bring the speed in?

[HoldApproach](../proofs/HoldApproach.v) checks the 1,126 static triangles on each version. Consider starting on a dry support that fails the slippery test. Require a point on a positive-area, non-death static floor at every quarter. This is the usual grounded entry question. The result allows as much time as needed.

* For the upper bends, take X ≤ −4900 and Y ≥ 2817. At X ≤ −3900 the high floors are all slippery. The lower floors there top out at Y −2027. Even allowing a gain of 4,800 per step, a supported approach has to spend **more than 500 units going west**. A fixed eastward brake needs another source of that movement.
* For the lower bend, take X between −2000 and −1820 and Z between −4200 and −4030. The target looks lined up with the entry from 1231. But across Z −2800 to −2500 the road only exists at X ≤ −4434 or X ≥ 1456. At yaw −25856 to −25169, with any nonnegative forward travel and at most 300 toward negative Z in one step, the approach needs **more than 500 units of total correction**. Count absolute changes in X and Z beyond the forward motion, separately, then sum over the whole path.

These tests use ideal static supports. A landing that starts braking on a slippery support, a turn before the bend, travel through air or large corrections can fall outside them. The next useful test should record how Mario enters braking and what supplies the correction.

## Even a fast exit needs a turn

Assume the 1155 and 1195 hold works and Mario can start a fresh airborne butt slide. He is facing uphill. He spends the first part of the flight moving away from the room, and fast travel makes that worse.

Give him any initial speed from +36 to +512. Let him steer through the entire flight, including a first rebound. Use the ordinary positive-speed air updates, grant up to ten units of side drift every move, and count the difference between actual positions and full movement vectors separately. Take X + Z ≤ −5750 at release and aim for X ≥ −6800, Z ≥ 5400 and Y ≥ −4587. For Y ≤ −3090, the ordinary vertical model allows **at most 56 moves**. That includes up to 80 of help at both landing queries, a rebound at +37.5, and an extra 37.5 on the last move.

| Release yaw | Extra X + Z needed by move 56 | Moves needed if each axis gets at most 500 extra | Required launch Y under the same gravity model |
| --- | ---: | ---: | ---: |
| −26500 to −24500 | ≥2,939.62000 | ≥59 | ≥−2889 |
| −25856 to −25169 | ≥3,515.78158 | ≥62 | ≥−2664 |

The second line covers the sampled high-speed hold headings. The first allows a wider release. These are **necessary** conditions. No input sequence or successful flight at the threshold is implied. To make a direct flight worth testing we need a different takeoff direction, a collision that changes facing or displacement, a substantial height gain or a new ground segment.

[BendFlight](../proofs/BendFlight.v) proves both rows. [TurnEnvelope](../proofs/TurnEnvelope.v) checks all generated headings. [TurnBudget](../proofs/TurnBudget.v) counts the effect of each speed change on all later moves. [TurnSites](../proofs/TurnSites.v) checks the finite sums. Run [the calculator](turn_budget.py) with `python -B docs/turn_budget.py` or add `--coq` for the direction tables. The same hypotheses on contact displacement and nonstandard actions apply as at [the arch](skip-flight.md#how-long-would-the-fast-arch-flight-have-to-keep-turning).

## Test queue

**Follow-up.** The [upper](../instrumentation/fast-reset/upper-bends.md) and [lower](../instrumentation/fast-reset/lower-bend.md) JP runs did not get into a hold. The [phase search](bend-entry.md) found a cleaner fourth-quarter entry from supplied conditions. None of the 30,960 starts in the two earlier-contact families held. [Modeled releases](../instrumentation/fast-reset/arch-edge.md#what-if-the-faster-bends-work) test the possible payoff separately. An emulator check starting from the supplied state remains outstanding.

1. Find a normal-entry input history that starts or keeps braking on the correct side of the gap. Check the slide test before assuming a C-up press works. Track inherited A and A released separately.
2. If validation from supplied conditions is authorized later, check the first four quarters at the exact 1466 coordinates, each lower and upper wall ID, the first failure near update 255, then B and C-up timing near release. Keep this test separate from any normal-entry result.
3. Check whether a single push near the +190 failure can change the approach while preserving braking. Inspect every quarter, especially the fourth where a returned wall hit matters.

The calculator omits dynamic objects and full action dispatch. The corner model filters nearby static triangles, selects floors by height priority, approximates the edge tests and stops when the local support model ends. Its longer paths are numerical hypotheses. No new controller or emulator tests were run.

Run `python -B docs/charge_sites.py` for the static scan and `python -B docs/brake_hold.py` for the focused check from the PSS proof directory. Add `--coarse` to the latter to compare all five corners.

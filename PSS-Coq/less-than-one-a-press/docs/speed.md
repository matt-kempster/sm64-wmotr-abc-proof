# How much speed can Mario use on Princess’s Secret Slide?

**Mario can leave the lower west rail in freefall at −401.375183 with no new A press.** A controller-only dive off that route produces **+373.625092** at wall 698, followed by −16 on the very next update. A different return keeps positive speed for four updates, starting at **+358.924561**. Only the first two readings clear the corresponding −345.845 and +360.845 targets. They occur in different actions and locations from the required transfer to T11.

**The largest speed reachable over every PSS input history is open.** The proof below gives exact limits on specified velocity components and on a constrained sliding-speed calculation at ten candidate spots. The replays establish speeds available from particular approaches. The distinction matters when a collision changes Mario's actual motion while the signed forward-speed field still contains a large number.

nim identified T11. Kieran made the high-speed and T11 reference recordings. The zero-A replays use the ordinary PSS spawn after preparing the castle window approach. No Mario state is supplied inside the slide in these runs. The [guide](guide.md) describes the separate half-press convention.

## Speeds reached with the controller

“Entry” in this table is the signed speed on the first freefall landing used to start charging. It is a sufficient example with the accompanying position, action, velocity and heading. It does not show that approaching any more slowly must fail. Sample numbers count completed inputs.

| Floor and front | First landing | Entry | Departure | Freefall speed |
| --- | ---: | ---: | ---: | ---: |
| 1131 / 767, lower west | 796 | −85.882851 | 1987 | **−401.375183** |
| 1541 / 1667, east crossbeam | 586 | −9.251571 | 3211 | −200.873627 |
| 1541 / 881, east entrance after the crossbeam | 3224 | −99.253548 | 4657 | −200.853333 |
| 1220 / 894, west entrance | 667 | −45.989571 | 4540 | −200.340363 |

The [normal-entry verifier](../instrumentation/normal-speeds.py) replays the four windows, compares each listed departure to every speed in its window and records [positions and velocities](../instrumentation/normal-speeds.csv). Another continuation at the crossbeam reaches [−200.967178](../hsg/upper-charge/README.md). The [inherited-A variant](../hsg/README.md) reaches −401.168152 on the lower rail. The west front comprises triangles 766 and 767. Kieran’s departure uses 767.

- **Backward release.** At sample 1986 Mario is on the lower rail at −399.996674. Of 65,536 unbuttoned next sticks, 30,357 give freefall. Kieran’s −401.375183 is the largest backward magnitude in that set. Stick (−7, −128) instead gives −401.377930 in a stomach slide, but the horizontal velocity is (0.138058, −89.999893). The slide loses the benefit of the bigger reading.
- **Positive peak.** From sample 1987, use 14 polls of (0, −100), then B with the same stick. At sample 2002 Mario has velocity (0, −60, −373.625092) in backward air knockback. At sample 2003 he has −16. All 65,536 B-only next sticks from 2001 gave that knockback action. The [JP verifier](../instrumentation/positive/verify.py) and [stock US comparison](../instrumentation/positive/README.md) agree on all 1,973 compared samples. The US emulator timed out during exit after writing the trace.
- **Positive speed that lasts.** The [triple route](../hsg/upper-alternatives/west-inputs.csv) reaches +358.924561 at (−6819, −4490.932, 3057.824) on sample 2033 in deceleration. It then gives +357.924561, +356.924561 and +355.924561 before the sign flips on 2037. This starts 1.920439 below +360.845 and points toward +X, −Z. The [wall 1044 study](../hsg/upper-alternatives/west.md) explains the remaining distance and loss of speed.

## Starting slowly at each candidate

The [mesh survey](../hsg/upper-alternatives/mesh.md) groups 96 intersections of a floor edge and an offset wall plane. Its downhill projection filter retained ten. It targets alternating backward ground and air motion near one front. This is a way of finding candidates, with no completeness proof for all possible ways to gain speed.

In [20 supplied landing tests](../instrumentation/entry/README.md), seven sites charged from zero signed forward speed. The table gives the initial sideways velocity with Z velocity zero and the best edge departure across all 65,536 unbuttoned sticks from **one late landing per successful run**. The [458,752 choices](../instrumentation/entry/sweep.csv) cover those seven updates only. An edge departure needs a front contact, freefall and the narrow position and floor checks in [sweep.py](../instrumentation/entry/sweep.py). It need not return on the next air update.

| Floor and front | Initial X velocity | Best freefall in sweep | Access from normal spawn |
| --- | ---: | ---: | --- |
| 1131 / 767, lower west | 0 | −400.949097 | Yes, different approach above |
| 982 / 768, lower east outer | +0.02 | −400.966339 | Open |
| 981 / 768, lower east inner | 0 | −200.925247 | Open |
| 1220 / 1687, west crossbeam | −0.0055 | −200.928589 | Open |
| 1541 / 1667, east crossbeam | +0.005 | −200.965591 | Yes |
| 1220 / 894, west entrance | −0.0055 | −200.928589 | Yes |
| 1541 / 881, east entrance | 0 | −200.924255 | Yes |
| 1133 / 766–767 | — | No loop in two placements | Open |
| 1408 / 766–767 | — | No loop in two placements | Open |
| 1409 / 768–769 | — | No loop in two placements | Open |

The zero-start trials preserve a landing action, downward velocity and orientation. The three zero-X rows began at complete horizontal rest. The others needed a small sideways component in the examples. No positive minimum initial forward **magnitude** is necessary once one of those seven exact landings is available. Reaching a landing from the spawn is a separate problem.

The inner east cycle on 981 crosses over floor 1409 about 103 units lower. The other six working examples cross over the death plane. A separate [−100 start on 982](../hsg/README.md) reached −401.057251 and traveled freely into the finish room. On 1541 / 1667 another [−100 start](../hsg/upper-charge/charge.md) reached −200.991806. These different starting states explain why the sweep values can be lower than earlier observations.

## What the Coq proof bounds

[MainTheorem.v](../proofs/MainTheorem.v) connects the two generated PSS collision arrays, the shared US and JP game code and the following statements. Every numerical maximum below uses single-precision operations and includes the endpoint. Decimal display is rounded. The exact bit patterns are in [GroundSpeed.v](../proofs/GroundSpeed.v) and [SlideSpeed.v](../proofs/SlideSpeed.v).

1. **Geometry.** [Mesh.v](../proofs/Mesh.v) verifies the floor normals, paired fronts and projection tests for all ten rows. [FloorWindow.v](../proofs/FloorWindow.v) computes the exact integer X ranges for the floor determinants at fixed Z. Requiring the same integer X inside either front triangle’s horizontal span leaves no X on 1408. On 1133 it removes the easternmost floor X of −6868. On the upper road it leaves X = 1456 on the west and X = 2275 on the east. These are truncated coordinates. Multiple pushes or a different Z can change the answer.
2. **Air return.** [Source.v](../proofs/Source.v) checks the Z update, both radius-50 queries, offset expression and strict rejection comparisons in Clight. [RailGate.v](../proofs/RailGate.v) and [AxisSpeed.v](../proofs/AxisSpeed.v) prove the largest inward Z component passing the single-plane offset test from Z = −1828 on the lower fronts or −1618 at the crossbeam is **400.000244140625**. The next float fails and the proof excludes every larger finite value. The unit-normal west entrance test from −2760 gives **400.00048828125**. The plane test alone ignores earlier side pushes, triangle containment and floor selection.
3. **Normalization.** [FrontData.v](../proofs/FrontData.v) checks the actual coefficients, including the slightly smaller normal on 894 than 893. Both west entrance triangles give the same pass and fail at the two adjacent test values. For oblique 881/882 with query X fixed at 2275.999755859375 and starting Z = −2760.0068359375, 400.020965576171875 passes and the following float fails. These two non-unit cases have endpoint tests only. A different X changes the oblique result.
4. **Ground departure.** [GroundSource.v](../proofs/GroundSource.v) checks the generated normal calculation and ground Z expression. Starting at the listed Z, the step adds floor-normal Y times (signed Z velocity divided by four). For each row [GroundSpeed.v](../proofs/GroundSpeed.v) proves zero inward speed meets the specified one-sided position test and identifies the largest finite inward speed meeting it. The chosen limit is the near edge of the adjoining side triangle at the five short sites. Elsewhere it is the far edge of the front wall’s radius-50 range. Crossing a side’s leading Z does not by itself prove the side pushes Mario.
5. **Signed speed.** [SlideSpeed.v](../proofs/SlideSpeed.v) checks the square-root assignment to forward speed and bounds its magnitude using the previous step and **|slideVelX| ≤ 8**. This explicit lateral allowance corresponds to at most two units of sideways motion per quarter-step before rounding on a level floor. It describes a narrow approach. It is not an invariant of PSS. The bound is attained in the calculation at the corner of the allowed velocity range. Whether the game can supply those components together is open.

| Floor / front | Initial Z | Stop at Z | Maximum inward Z | Maximum sliding magnitude for lateral speed ≤ 8 |
| --- | ---: | ---: | ---: | ---: |
| 981 / 768–769 | −1828 | −1778 | 201.245590 | 201.404541 |
| 982 / 768–769 | −1828 | −1728 | 402.539581 | 402.619049 |
| 1131 / 766–767 | −1828 | −1728 | 403.986206 | 404.065430 |
| 1133 / 766–767 | −1828 | −1728 | 403.979980 | 404.059204 |
| 1220 / 893–894 | −2760 | −2810 | 200.993530 | 201.152679 |
| 1220 / 1687–1688 | −1618 | −1668 | 200.993271 | 201.152420 |
| 1408 / 766–767 | −1828 | −1728 | 403.974518 | 404.053711 |
| 1409 / 768–769 | −1828 | −1728 | 402.552765 | 402.632263 |
| 1541 / 881–882 | −2760.0068359375 | −2810 | 200.966049 | 201.125214 |
| 1541 / 1667, 1671 | −1618 | −1668 | 200.993271 | 201.152420 |

The separate `target_requirements` result drops the lateral allowance. At the four upper sections and on 981, staying within the specified Z limit at magnitude 345 or above requires **more than 279 sideways speed**. At 360 or above it requires **more than 297 sideways speed**. The component bounds apply to either sign of the sliding magnitude. This is why extending a straight upper charge is a poor way to reach either target.

These arithmetic results require the slide components to be the ones used for the ground step, ordinary single-precision square root for `sqrtf`, and the indicated start and query conditions. Clight expression checks establish the source operations. The proof does not execute the entire game, prove that every reached state follows these expressions, or link JP and US compiled ROM behavior to those Clight executions. The ground and air limits apply at different times. Kieran’s −401.375183 departure is compatible with the lower air limit because the next air-control update can change velocity or leave the loop altogether.

## Remaining work

The most promising alternate source is **982**. Test normal access to the eastern rail near (−5742, −3925.24, −1828) facing away from the front. The slow-start result removes the need to aim for a −100 approach in the first test. For the strongest existing route, look for a change of action or earlier positive reflection preserving more of the 1131 release.

Proving a global maximum requires covering all reachable charging mechanisms, including oblique and multiple-wall motion, all actions and both A histories. For each claimed extremum it requires a controller path attaining it and an upper bound ruling out larger values. A minimum entry-speed proof also needs a precise first-entry condition and a lower bound over all preceding paths. The ten cases alone cannot discharge those obligations.

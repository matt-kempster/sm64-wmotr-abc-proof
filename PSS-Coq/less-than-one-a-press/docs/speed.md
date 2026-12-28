# How much speed can Mario use on Princess’s Secret Slide?

**[Rocq maxima by charging spot](charge-maxima.md)** Both arch posts have the same +272.877533 local contact ceiling. From Rory’s prepared +295.8 start the last qualifying speed is +401.168793 at his original yaw or +418.456848 with a free choice of final heading. Floor 868 reaches +612.208862 on the last fully supported update of one prepared straight run. On 982 and 1131, the fastest stick for the speed display keeps Mario grounded. The report separates these results from verified departures.

**Mario can leave the lower west rail in freefall at −401.375183 with no new A press.** A controller-only dive off that route produces **+373.625092** at wall 698, followed by −16 on the very next update. A different return keeps positive speed for four updates, starting at **+358.924561**. Only the first two readings clear the corresponding −345.845 and +360.845 targets. They occur in different actions and locations from the required transfer to T11.

**The largest speed reachable over every PSS input history is open.** The proof below gives exact limits on specified velocity components and on a constrained sliding-speed calculation at ten candidate spots. The replays establish speeds available from particular approaches. The distinction matters when a collision changes Mario's actual motion while the signed forward-speed field still contains a large number.

nim identified T11. Kieran made the high-speed and T11 reference recordings. The zero-A replays use the ordinary PSS spawn after preparing the castle window approach. No Mario state is supplied inside the slide in these runs. The [guide](guide.md) describes the separate half-press convention.

## Braking above the tunnel exit

The [floor 868 study](../braking-speed/access-and-transfer.md) reached +617.100464 from a supplied +35 pose. Rocq gives an upper bound of +626.88481 for straight charges under the stated acceleration and progress conditions. The [controller climbs](../braking-speed/access-and-transfer.md#climbing-beneath-868) gain 151.792 uphill or 9.676 under 868. The [high rollout](../braking-speed/access-and-transfer.md#earlier-airborne-approaches) reaches 1571 at +99.623 after landing on 853, still 532.302 units below 868. Rocq excludes direct falls from sloped static supports with travel bounded by 200 units per update plus the stated allowances and height assumptions. A separate prepared descent reaches 1510 at +107.998787 in knockback. Neither speed changes the controller records above.

## Speed needed to leave 1186

[Exit1186.v](../proofs/Exit1186.v) gives a required chute-mouth magnitude of **365.696167** for the +319.696167 departure under the nine-cut unit-loss model with at most 157 extra units of travel. The [refined controller run](../instrumentation/exit-1186/README.md) crosses at −360.112274 and reaches the right strip at +290.112274 with yaw −13765. Supplying the target speed and yaw −20519 completes the box-star pickup. Another assisted exit works at +318.760315 and yaw −20422. The fast rear turn clears the mouth requirement, but reaching the earlier 1048 turn from the measured 1135 bend requires over 547 extra units under the stated conditions.

[RearWalk.v](../proofs/RearWalk.v) gives a conditional **364.671** ceiling at the chute for an ordinary backward turn from Z 6475, facing −32768 and starting at magnitude at most 384.971. This leaves a gap of **0.089315** even for the cheaper 1186 example under the road conditions above. The [calculation and its movement assumptions](../instrumentation/rear-walk/README.md#what-rocq-checks) allow side clamping. They exclude the rapid facing change at the rear sidestep. The [controller tests](../instrumentation/rear-walk/README.md) distinguish that −376.783966 straight exit from the −361.883850 west turn and −354.183807 east turn.

## Speed remaining at sample 3695

[Before1190.v](../proofs/Before1190.v) combines the East release result with a particular movement schedule. With at most one unit of sideways reset speed, 19 backward air moves losing at least 0.849 each, three holds, 20 walking moves losing at least 1.099 each and 69 unit losses, the remaining magnitude is below 294.02. At most 48 unit losses fit the −314.696167 target. The faster [controller approach](../instrumentation/before-1190/README.md) reaches −293.883850. An independent ground-step obstruction at the exact target survives a larger starting speed. These constraints leave different schedules and nearby positions open.

## Speeds reached with the controller

The [release replay check](../instrumentation/charge-conditions/README.md) confirms that both lower records satisfy the tighter numerical conditions of the [release theorem](charging-limit.md). The [nearby search at 310](../instrumentation/near-charge/README.md) found close returns only on 982 and 1131 in the sampled backward movements. A separate geometric check of 21 closer rail tops leaves no candidate for the specified same-height landing even with several simultaneous walls. A [new 982 replay](../instrumentation/into-1042/README.md) brings Mario within 0.000782 horizontal units of the prepared 1042 exit with a 48.638 speed deficit.

“Entry” in this table is the signed speed on the first freefall landing used to start charging. It is a sufficient example with the accompanying position, action, velocity and heading. It does not show that approaching any more slowly must fail. Sample numbers count completed inputs.

| Floor and front | First landing | Entry | Departure | Freefall speed |
| --- | ---: | ---: | ---: | ---: |
| 1131 / 767, lower west | 796 | −85.882851 | 1987 | **−401.375183** |
| 982 / 768, lower east | 917 | −42.048725 | 3584 | **−401.120728** |
| 1541 / 1667, east crossbeam | 586 | −9.251571 | 3211 | −200.873627 |
| 1541 / 881, east entrance after the crossbeam | 3224 | −99.253548 | 4657 | −200.853333 |
| 1220 / 894, west entrance | 667 | −45.989571 | 4540 | −200.340363 |

The [east verifier](../instrumentation/east-charge/verify.py) checks the 982 window under both A histories. The [normal-entry verifier](../instrumentation/normal-speeds.py) replays the other four windows, compares each listed departure to every speed in its window and records [positions and velocities](../instrumentation/normal-speeds.csv). Another continuation at the crossbeam reaches [−200.967178](../hsg/upper-charge/README.md). The [inherited-A variant](../hsg/README.md) reaches −401.168152 on the lower west rail. The west front comprises triangles 766 and 767. Kieran’s departure uses 767.

**Floor 982.** Grab the side of 895 at wall 1050, climb slowly and steer the resulting backward stomach slide along the rail. Mario first reaches 982 at −32.998432 and starts the repeated landings twelve updates later. After 1,334 returns, the fastest freefall among all 65,536 unbuttoned sticks from that last landing is −401.120728. The [original return](../instrumentation/east-charge/README.md) lands in the finish room at −384.772064 and returns uphill at −360.672058 on 1404. The stock US game matches the released-A JP replay over 3,656 samples.

**[Earlier finish-room turn](../instrumentation/early-turn/README.md).** From the same release, the platform front at Z = 5271 saves three updates to the chute mouth but carries −358.168457 there versus −376.781799 via the back wall. At the bend the speeds are −341.168457 and −360.781799. On this front approach 4,148 of 65,536 unbuttoned landing sticks keep Mario at the front through the next neutral update. Under the stated lateral movement and timing assumptions the mouth magnitude is below 360.51. A separate turn to −X retains positive speed for four updates starting at +358.881683. These are controller checks and a conditional estimate outside the Coq boundary.

- **Backward release.** At sample 1986 Mario is on the lower rail at −399.996674. Of 65,536 unbuttoned next sticks, 30,357 give freefall. Kieran’s −401.375183 is the largest backward magnitude in that set. Stick (−7, −128) instead gives −401.377930 in a stomach slide, but the horizontal velocity is (0.138058, −89.999893). The slide loses the benefit of the bigger reading.
- **Positive peak.** From sample 1987, use 14 polls of (0, −100), then B with the same stick. At sample 2002 Mario has velocity (0, −60, −373.625092) in backward air knockback. At sample 2003 he has −16. All 65,536 B-only next sticks from 2001 gave that knockback action. The [JP verifier](../instrumentation/positive/verify.py) and [stock US comparison](../instrumentation/positive/README.md) agree on all 1,973 compared samples. The US emulator timed out during exit after writing the trace.
- **Positive speed that lasts.** The [triple route](../hsg/upper-alternatives/west-inputs.csv) reaches +358.924561 at (−6819, −4490.932, 3057.824) on sample 2033 in deceleration. It then gives +357.924561, +356.924561 and +355.924561 before the sign flips on 2037. This starts 1.920439 below +360.845 and points toward +X, −Z. The [wall 1044 study](../hsg/upper-alternatives/west.md) explains the remaining distance and loss of speed.

## Starting slowly at each candidate

The [mesh survey](../hsg/upper-alternatives/mesh.md) groups 96 intersections of a floor edge and an offset wall plane. Its downhill projection filter retained ten. It targets alternating backward ground and air motion near one front. This is a way of finding candidates, with no completeness proof for all possible ways to gain speed.

In [20 supplied landing tests](../instrumentation/entry/README.md), seven sites charged from zero signed forward speed. The table gives the initial sideways velocity with Z velocity zero and the best edge departure across all 65,536 unbuttoned sticks from **one late landing per successful run**. The [458,752 choices](../instrumentation/entry/sweep.csv) cover those seven updates only. An edge departure needs a front contact, freefall and the narrow position and floor checks in [sweep.py](../instrumentation/entry/sweep.py). It need not return on the next air update.

| Floor and front | Initial X velocity | Best freefall in sweep | Access from normal spawn |
| --- | ---: | ---: | --- |
| 1131 / 767, lower west | 0 | −400.949097 | Yes, different approach above |
| 982 / 768, lower east outer | +0.02 | −400.966339 | Yes, different approach above |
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

The [next-release theorem](charging-limit.md) tightens the speed limit on the lower rails by following an ordinary air return through steering, slope acceleration and friction. For a returning sideways speed of at most 1, it gives **below 401.126 on 982** and **below 401.406 on 1131** under the listed conditions. On the five short ground tests a magnitude of at least 309 needs over 234 sideways speed.

**[The upper rail by T11](../instrumentation/rail-1023/README.md)** has a separate geometric exclusion. [InsideRail.v](../proofs/InsideRail.v) checks all 1,126 triangles in each generated PSS map. None of the 28 local walls has a post-push window meeting the integer floor test for 1023, 1033, 1032 or 1029 under the single-wall assumptions. The same test admits the working 982/768 point. From the four actual 1023 recoveries all 262,144 first-stick checks started a butt slide. In 1,172 longer steering tests Mario reached 1033 within six updates with speed at most 12.968. Other mechanisms remain open.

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

## The last ground quarter-step into nim’s T11

**[A slide can launch below 306](t11-minimum.md).** On floor 1510 the exact minimum rounded slide speed for the direct pair with corrected X ≥ 919 is 305.98638916015625 including initially obstructed seams, or **305.98699951171875** when the starting upper probe misses 1037 and 1038. Three prepared JP pickups attain the latter. A comparable exit on 1515 needs horizontal length above 307.53 even with overlap. On 1511 any length ≤ 307 requires an initial overlap. [Prepared lower starts](../instrumentation/contact-306/neighbor.md) produce much cheaper drops but fail the return to 1033. The unrestricted minimum remains open.

**[The facing table changes the answer](t11-facing.md).** With velocity generated from facing and signed speed, from X > 993 and Z < −5614 on the direct ground step, the minimum absolute forward speed is **305.9595947265625** to touch both walls and **306.0458984375** to do so with corrected X ≥ 919. A [prepared JP finish](../instrumentation/contact-306/README.md) takes the box star at the second threshold. From the controller corner by 1192, the corresponding minima are **316.3651123046875** and **316.463592529296875**.

### Allowing independent velocity components

[The direct approach check](../proofs/T11Ground.v) asks what horizontal velocity can reach wall 903 on the final quarter-step from floor 1510. It checks the X and Z expressions and the upper wall call in the generated US and JP code. Both generated maps give a Y normal of **0.9835166335105896** for 1510 and the same wall plane for 903, using correctly rounded square root. The check requires the pre-push X to be at most 919 and the signed plane offset to be at least −50. Those are the outer triangle’s right edge and the far side of the radius-50 band.

Rocq proves **exact minima for simultaneous geometric contact with both walls** over the indicated domain of finite binary32 states. The [pair check](../proofs/T11Pair.v) tests all six projected triangle edges, both radius bands, the explicit X edge and both vertical ranges. The threshold vectors meet every test. Both generated maps supply the vertices, and the US and JP Clight checks locate the six rejection tests and both correction expressions. The values displayed below are rounded.

| Position immediately before this quarter-step | Minimum westward velocity −vx | Minimum horizontal magnitude |
| --- | ---: | ---: |
| X ≥ 993 and Z ≤ −5614 | 300.960723877 | **305.890077048** |
| X ≥ 995.24603271484375 and Z ≤ −5615.865234375, including the reached `corner` point | 310.095428467 | **316.287704011** |

At the limiting X and Z, the first vector is (−9861881/32768, 14337580/262144) and the second is (−10161207/32768, 16326199/262144). Both pre-push queries give X = 919, Z = −5600.5517578125 and a plane value of −50. The magnitude is the Euclidean length of the two binary32 velocity components **used for this step**, after any speed change. The proof checks the adjacent float at each threshold. Monotonicity bounds a narrow interval of westward velocities. Farther west a projection argument accounts for rounding and excludes any improvement.

At starting Y = −2369 and −2368.881103515625 respectively, the upper query at Y + 60 also has offset −47.265625 on 1034. Applying just 903 then 1034, with both offsets evaluated at the same original point, gives **X = 918.8905029296875 and Z = −5597.5068359375** in both cases. This X lies west of the edge, as in a [known missed return](../instrumentation/late-1042/README.md). That comparison alone does not settle the next update.

The minima assume finite X and Z with absolute values at most 7,000, finite velocity components of absolute value at most 512, the floor 1510 normal, the upper query without intervening displacement and XY projection. The Y test uses the raw vertex ranges. Neither witness establishes controller reachability, a minimum signed `forwardVel`, execution of both pushes in the game, or a successful launch and landing. Air steps, earlier pushes and approaches outside the position ranges can differ. The speed field and the horizontal length of two independently chosen components are distinct quantities.

## Carrying speed to the upper reflections

**[Changing only the last air stick on the 982 record route is insufficient under the ordinary rear-flight conditions](transport-1042.md#how-different-would-the-last-return-on-982-have-to-be).** The 1042 exit target requires more than 8.45 sideways on the air return and a release magnitude above 401.214. Testing every raw stick pair with no buttons at sample 3583 gave at most 4.1961 sideways among the 9,525 freefall landings on 982 at Z = −1828.

The [nine-section transport proof](transport-1042.md) shows why the measured 982 return does not supply the prepared late 1042 approach under the stated travel assumptions. The path to the setup requires more than 833 extra travel units. Even targeting just the departure after the turn needs more than 279 extra units. At the measured mouth speed on the close42 replay, the bound at its exact departure X/Z is **315.258118**, still 20.638 short even with ideal steering. The tighter 982 release class gives an exit ceiling of 335.808 under the separate rear-flight inequality and no excess travel.

**[The 1192 bypass](../instrumentation/bypass-1192/README.md) reaches floor 1510 one quarter-step from T11.** The controller has −270.074 at (995.246, −2368.881, −5615.865). The next step covers at most 66.160 units before corrections. A direct upper query needs at least 77.769, or about 317.288 starting magnitude under the local real-coordinate calculation. Supplying +317.469 and yaw −14288 gives a launch at +316.469, landing on 1033 and a JP box-star pickup. A faster controller route carries −318.163 at 1192 but heads almost entirely toward positive Z. The fastest of four nearby controller freefalls retains −279.818 before a Z recovery that erases the speed. These are different routes. The local calculation places no global lower bound on T11 speed.

**[Two changed approaches through 1008 reach 1041](../instrumentation/feed-1041/README.md).** Mario departs at −291.651 or −262.635, and at +306.150 via the neighboring 1009 triangle. All three have positive Z velocity. On the direct path, the fastest recorded clean 1008 reflection has −333.126923. The bend makes the old 1186 target 246.236 travel units too far under unit deceleration and the road-section assumptions. Two supplied pre-1041 motions at controller-reached positions lead to T11 at +309.211 and +309.127 and collection of the box star. The latter uses the exact magnitude available 16 updates after the fast 1008 bounce. Even varying all 65,536 headings there gives a first 1041 reflection no earlier than update 20 in uninterrupted neutral deceleration, three updates too late for this second line.

**[The fast 982 return](../instrumentation/incoming-1189/README.md) reaches a usable approach at −314.473.** From −370.473 at the chute mouth it takes 56 updates to get to X = 1815.069, Z = −5656.777. The controller route misses 1189. Supplying only yaw −7553 there yields +313.473 at 1189, +309.473 at T11 and a JP box-star pickup. That yaw is 91.21° from the measured facing. Another controller route gets within 2.50° of the earlier −7554 target, but is 27.388 speed units short of its −314.211 approach. Combining speed and direction remains open.

**[The later T11 landing](../instrumentation/lower-t11/README.md) lowers the demonstrated launch speed to +306.048 in a prepared JP test.** A separate +317.613 launch lands on the next update and also collects. At a controller-reached butt-slide corner, scaling +42.001 to +327.75 once produces a +328.270 launch and pickup. These are conditional successes. Kieran’s +332.614 cutoff remains specific to the original setup.

The earlier 982 routes reach 1189 at −307.537, +300.315 and +297.537. The third position yields the star with a one-time change to +313.211 and yaw −14096, launching four updates later at +309.211. The four-section distance calculation for this departure requires at least 357.211 magnitude at the mouth. This return has 373.537 but takes 76 more updates, 16 more than its speed allows at the desired departure magnitude. No tested controller-only approach completes the pickup.

The [early east turn](../instrumentation/early-east/README.md) skips wall 1135 from 982 and reaches 1189 at −302.689. One alternate turn reaches +294.660 there. Another gets within 0.196 units of the reference position at +283.951. The latter needs a change to +336.875 and yaw −13895 for the demonstrated inherited-A pickup. The controller routes miss T11.

The revised fast rear turn reaches −376.783966 at the mouth. Even dropping all road constraints after Z = −1778 leaves 186.48 units missing at the reference 1189 bounce under unit deceleration and no extra net travel. The [one-bend calculation](../instrumentation/early-east/budget.py) needs 376.845001 to allow a 41st movement. Under the stated lateral demand, flight controls and rear timing assumptions the mouth magnitude is below 376.803. This limit is specific to that schedule.

The [fast reset study](../instrumentation/fast-reset/README.md) keeps the −376.783966 mouth speed and changes the first turning wall. The usual 1135 reflection gives +353.783966 at yaw +15514. The alternative 1139 reflection gives +352.783966 at yaw +6614 one update later. By the last update above the direct 306.045898 threshold, the best completed X on that alternative is −2517.192871. The [static X scan](../instrumentation/fast-reset/README.md#how-much-freedom-does-changing-x-buy) also finds two earlier timings on 1136. Both have the same outgoing yaw as 1135.

[Returning to stick control](../instrumentation/fast-reset/flags.md) on the usual line takes until the freefall poll at 3689. With stick (0, 127) the result is +302.931793, rising to +306.194519 on 3711 if held. At that point Mario is airborne at X 7145.226, Z 2330.193, yaw 7978. The direct ground launch requires a different location, direction and action. On the 1139 line Mario eventually stops at the rear wall and can exit first person there.

[Earlier freefall](../instrumentation/fast-reset/early-ground.md) requires a different floor or a different action on the measured approach. All 29,324 reconstructed quarter steps strictly before the first bend contact went uphill. The [road proof](../proofs/EarlyGround.v) caps the exact drop at 28.53 across 26 road triangles when Z does not increase. The binary32 result allows one unit of height error per endpoint and up to 300 units of positive Z displacement. A slower controller route bypasses 1135, turns on 1140 and leaves the ground at +318.883850. Control returns on 3671 with positive Z motion, below the known launch.

From [floor 982](../instrumentation/sequence-entry/README.md), one controller route completes 1044 → 1186 → 1041 → 1189 at −207.064, +203.064, −198.064 and +193.064. A different line is within 11.56 units of the reference 1189 bounce at +297.336. After a one-time change to +338.125 and yaw −14016 that second line gives a full inherited-A pickup in JP. Its natural motion misses T11.

The [distance table](../instrumentation/sequence-entry/budget.csv) compares two earlier 982 mouth speeds with all eight walls and intervening updates. Under the four road constraints, uninterrupted unit deceleration and no extra net travel, the exact 1189 departure needs at least 377.845 at the mouth. The faster turn in that table has 376.782. The [sampled speed changes](../instrumentation/sequence-entry/speeds.csv) at 27 fixed reference states preserve the scheduled route to launch with at most 0.10 reduction in magnitude among the values tested. Different positions and timings remain open.

## Remaining work

Two [controller branches on 982](../instrumentation/east-charge/README.md#which-speed-is-limited-by-the-wall) reach exactly the last passing air Z velocity, 400.000244140625, and the next float, 400.000274658203125. The first lands and the second leaves the front in both JP and US. This demonstrates attainability of the one-plane endpoint here. The larger signed departure is measured on a different update. A remaining question is how much changing the final landing and release heading together can improve the turn from either lower rail.

Proving a global maximum requires covering all reachable charging mechanisms, including oblique and multiple-wall motion, all actions and both A histories. For each claimed extremum it requires a controller path attaining it and an upper bound ruling out larger values. A minimum entry-speed proof also needs a precise first-entry condition and a lower bound over all preceding paths. The ten cases alone cannot discharge those obligations.

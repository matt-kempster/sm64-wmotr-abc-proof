# Can a retreat buy a higher climb?

**Two [western climbs](west-rhythm.md) now reach Y −3906.93408203125 on floor 1406.** This puts Mario 680.06591796875 units above the finish-room floor. Both runs use controller inputs from the window with A held, break the box and keep the child star active. Rocq gives the same ceiling for the first four ordinary movements from a small region at the final wall contact. The global maximum remains unknown.

## Testing the ceiling against controller histories

**The unrestricted ceiling is open.** The controller record is 680.065918 above the room. [HillRoute](../proofs/HillRoute.v) now gives **709.0855** on either wall for the same class of histories as before, a difference of 29.019582. We can look for a failure of the assumptions before anyone beats the height record.

### Why the bound falls by 0.115

On the exact update where a wall restores speed, the response inequality pays for the change of height before adding the new squared speed. Write K for the squared horizontal speed and E for K + 20(h + 3879). At the start of the exceptional window, E ≤ K. This gives Y ≤ −3878.6 on that update because Y differs from h by at most 0.4. Thereafter at least one movement has been spent and E ≤ 16.01 − 2.3 = 13.71. Even giving Mario zero residual speed gives Y ≤ −3877.9145. The old 709.2005 bound allowed the entire 16.01 to count toward height immediately. The path definition and its hypotheses have not changed.

### How to disprove coverage using just one controller sample

Use the stored X and Z slide components while sliding. For other movements use the horizontal velocity. The new theorem `hill_screen_checked` projects out the unknown support height and wall history. Put **D = K + 20(Y + 3879.4)**.

* At D ≤ 0 the general allowance covers the sample regardless of action. If this holds at every sample, use h = Y at each one and the general allowance alone suffices.
* Above zero, the existing proof needs more information about the transition. This alone does not disprove coverage.
* **D > 16** is inconsistent with the proof if speed exceeds 16 or Mario is outside both rectangles below. **D > 32.01** is inconsistent everywhere. Both conclusions follow from the allowed height error, the time-dependent slide speed bound and the extent of the two windows. A violation disproves coverage of that history. The height ceiling itself might still hold by another argument.

| Side | X | Z | Y necessary if D > 16 |
|---|---|---|---|
| East | −5835 to −5727 | −3049 to −2932 | above −3891.4, at most −3877.9145 |
| West | −6833 to −6699 | −2946 to −2804 | above −3891.4, at most −3877.9145 |

For example at the exact western record height, speed **23.806** would already falsify coverage. At Y −4000, **49.275** would suffice. These are rounded-up targets for the controller search, not demonstrated speeds. The Y lower endpoint of each cuboid follows from K ≤ 256 and D > 16.

### What the controller checks found

The [JP calculator](../instrumentation/fast-reset/hill_budget.py) verifies the raw controller streams from the normal window warp, following Kieran’s opening. It checks box break at sample 4245 and tracks the child star from 4254. For the test D ≤ 0 it takes the larger squared length of the movement and stored slide vectors, so a stale component can only make the test stricter. It compares near-maximum values with rational arithmetic. No in-course position or velocity is supplied. These are finite calculator observations separate from the theorem.

| History | Samples from box hit | Largest D | Sample | One-update button alternatives |
|---|---:|---:|---:|---:|
| East through 6733 | 2,489 | −1225.800 | 6701 | 33,705 |
| West 183 through 7111 | 2,867 | −544.315 | 7109 | 39,345 |
| West 204 through 7099 | 2,855 | −544.315 | 7097 | 39,060 |

All **8,211** post-hit observations, counting shared prefixes, passed the general allowance. The closest was on the west two updates before the peak. Mario was at Y −3907.415771 with speed about four. The general allowance there extends to 23.671.

For each update from 4458 through 6704 on the east and 4489 through 7111 and 4496 through 7099 on the west, retain that update’s recorded stick. Try all 15 alternatives to A alone among holding or releasing inherited A, B, Z and C-up. Restore the controller-derived prefix before each trial. In **112,110** changes the action, position, facing and stored slide velocity never changed on the tested update. `INPUT_ABOVE_SLIDE` stayed set, so B cannot request the stomach-slide rollout there. A camera or button change could affect a later update.

We also tested **4,032** downhill turns. From the east peak or the first west peak, aim along slide yaw for 0, 2, …, 26 updates. Then aim at one of 72 fixed offsets from the current slide yaw for 130 updates with A held or released throughout that turn. The largest D after either crest was −550.171 on the west and −1231.079 on the east. None broke the general allowance or gained height over the crest. This leaves longer retreats, changes during the turn, earlier approaches and unfamiliar actions open. The next useful counterexample search is a sustained wall brush that retains sideways speed on the descent. Score D at every movement, including those well below the peak.

The [saved results](../instrumentation/fast-reset/hill_budget.txt) include the strongest observed D in each test. The selected audit of `hill_screen_checked` passed with four permitted foundations. All 227 modules were connected to the main theorem. This audit checks the proof under its stated assumptions. The game-to-proof connection for every legal history remains open.

To repeat, first generate the [raw controller files](west-rhythm.md) and use the PSS project directory.

```powershell
& ../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe -B instrumentation/fast-reset/hill_budget.py
```

```bash
OCAMLRUNPARAM=o=9,i=524288 bash pipeline/discipline-check.sh --build-timeout 900 --assumption-timeout 900 PSS.Proofs.HillRoute hill_screen_checked
```

## Can a downhill retreat build sideways speed against a wall?

**Yes, for sustained stretches. No tested release converted it into a higher climb.** The [JP controller search](../instrumentation/fast-reset/hill_brush.py) starts at the window with inherited A, breaks the box and climbs to the west peak on 7111 or the east peak on 6704. It searches only the raw inputs after those climbs. It measures the component of the stored slide velocity pointing into the reported wall after the game responds. That component can grow while the wall keeps Mario from actually moving sideways.

A contact counts when this inward component exceeds 1. The [results](../instrumentation/fast-reset/hill_brush.txt) cover 2,589 steering schedules from the west and 2,564 from the east. Each schedule changes the requested stick angle relative to the current slide yaw. The search first tries two stretches, then changes directions and durations on promising lines. Different requests can quantize to the same inputs. The 14 distinct winning pad sequences were independently replayed from the window, checking the same child star and the endpoint. These are separate runs.

| Approach | Consecutive updates | What happened |
|---|---:|---|
| West, along 1130, 785, 772 and 779 | 98 | Lost 440.105 height between the first and last contacts. Ended with 32.998 inward speed. |
| East, along 783, 784 and 770 | 94 | Lost 503.439 height. Ended with 16.873 inward speed. |
| West to the opposite wall, 770 | 18 | Inward speed grew from 43.183 to 69.166. Z velocity was still +40.065 downhill. |
| East, on 784 alone | 13 | Reached 21.226 inward speed at Z −1781.907. At that point the stored vector was (+20.201, +37.354), already near the downhill end of 784 at Z −1778. |

### A specific limit of the proof

On a [different east descent](../instrumentation/fast-reset/brush-east-gain.csv), compare samples 6732 and 6741. All ten samples have floor 1404 and wall 784. Across those nine movements the observed D above increased from −1287.010 to −1227.033, gaining **59.977**. This cannot be attributed to a seam between two endpoint floors.

Here is why that matters. In a [HillRoute](../proofs/HillRoute.v) `move` with final squared speed above 16.01, the speed-four response is unavailable. Adding the ordinary response inequality to [HillFuel.cost](../proofs/HillFuel.v) gives K′ + 20h′ ≤ K + 20h. If that held on every movement, the intermediate terms would cancel. The endpoint height errors of at most 0.4 each could then allow D to rise by at most 16. The [exact rational comparison](../instrumentation/fast-reset/hill_brush_exit.py) of the recorded binary32 values shows an excess over this allowance of **43.977**. At least one of the nine movements therefore fails the full ordinary slide conditions for any consistent choice of h. The calculation uses the existing theorem and a separate arithmetic check of the replay.

This rules out a proposed shortcut to the universal proof, namely applying the ordinary slide inequality everywhere. **It does not violate the actual conditional ceiling.** Every stored slide sample in the search still passed D ≤ 0, where HillRoute accepts the movement regardless of the slide conditions.

### Slowing the retreat on 784

The [follow-up from the window](wall784.md) reduced average downhill Z advance over 13 contacts from 33.272 to **14.865** units per update. The stomach slide sustains 21 consecutive contacts. It ends with **24.536** speed into the wall and **12.567** along it. All 65,536 next sticks with A held reflect. For the slow approach under the stated conditions, Rocq proves that keeping X speed at least 24 requires more than 11.245 Z speed. The exact exit can lead through 779 to an uphill turn and 3.308 units of recovery after dropping 75.881. A separate, faster route regains 8.600 after dropping 87.015. Neither beats the previous climb.

### What happens when Mario tries to turn back?

The [release comparison](../instrumentation/fast-reset/hill_brush_exit.txt) replays six approaches from the window. From 237 contacts it tries each of 32 fixed relative stick directions for up to 64 updates, stopping on a change of action, Z above 4200 or Y below −4484. Across 7,584 branches and 386,283 checked slide updates, no endpoint regained its own starting height. Even the smallest stored Z velocity was +3.034 downhill. A changing direction after release, earlier turns, other actions and longer returns remain open.

### Can this reach the pillar on 1393?

The entire top of 1393 is at Y −3057, or **1,530 above the room**. That is 849.934 above the west record, 883.996 above the east record and 820.9145 above the conditional ceiling. The [successful second visit](two-visits.md#visit-two-from-a-supplied-descent-to-a-real-pickup) lands at +257.650 there, then relaunches and bounces on 1585. Neither current climb reaches that pillar. Another origin for a similar bounce could avoid it.

To reproduce, use the controller files and JP runtime above and the static table from `node instrumentation/fast-reset/t11_static.js`. Run in the PSS project directory. The second script reads the first script's traces in the build directory.

```powershell
$jp = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B instrumentation/fast-reset/hill_brush.py
& $jp -B instrumentation/fast-reset/hill_brush_exit.py
```

## What counts as a climb

Start at the normal PSS window warp with A already held. The existing launcher puts Mario at the window in the castle, outside the measured run. Entering the castle from a fresh save is outside this question. The window performs the warp. No Mario, camera or object values are supplied in PSS. This replay keeps A held throughout. An upper bound must also allow releasing A without pressing it again.

For this investigation the record is the largest **absolute Mario Y after breaking the box in the same visit**, while the star is available or being spawned. Measure from a fixed reference so a player cannot inflate the record by retreating farther downhill. The witness uses completed updates. The proofs below concern individual floor queries, which may occur partway through an update.

| Event | Sample | Y |
| --- | ---: | ---: |
| Box first enters its hit action | 4245 | −4368 |
| East landing | 4457 | −4581.4560546875 |
| East peak on 1412 | 6704 | −3940.995849609375 |
| West landing, first line | 4488 | −4582.89013671875 |
| West peak on 1406, first line | 7111 | −3906.93408203125 |
| West peak on 1406, second line | 7099 | −3906.93408203125 |

The old east peak is **427.004150390625** above the box hit, **640.460205078125** above the east landing and **646.004150390625** above the Y −4587 finish-room floor. The child of this particular box appears on 4254 and remains active through 6733. The [replay checker](../instrumentation/fast-reset/climb_continuous.py) uses Kieran’s opening with the inherited-A changes, then the project’s controller sequences. It verifies the ordered stream of 6,700 raw polls numbered 34 through 6733. The numbering follows the movie convention. The launcher handles the initial spawn and idle polls. Both a fresh reconstruction and an independent run from the exported raw inputs matched the archived JP trace on X, Y, Z, signed speed, facing and action at every one of those 6,700 samples. This is a calculator replay with a trace comparison. Rocq has not executed the game from those inputs.

## Where the first improvement over the east climb could occur

**Scope of the earlier checks below.** The terms “peak” and “record” in the earlier searches refer to the east threshold of −3940.995849609375. In particular, the eight first-crossing boxes use that fixed threshold. They do not cover all improvements over the new western peak.

Look for the first crossing above the replay peak. It could happen on any attempt, even after many retreats. These checks apply to JP and US static geometry. Only JP has the new replay.

* [StaticAltitude](../proofs/StaticAltitude.v) bounds upward static floor results by Y 7035 over the two 1,126-triangle maps. Only 688 and 689 can return more than 6144.125. This bound on returned floor heights says nothing about whether Mario can climb onto them.
* [BelowSeam](../proofs/BelowSeam.v) rules out beating the peak anywhere on triangle 1409. A plane bound handles the interior and exact binary32 comparisons handle the five remaining integer queries at the edge. Combined with the static scan, at most eight faces can beat the record by at most one unit. At most 14 can improve it on an ordinary query from Y between −8192 and the record. At most 30 can do so on a ledge probe 160 above that base. These sets may overlap.
* [RiseToRail](../proofs/RiseToRail.v) checks all 50 possible low starting faces against 981, 982, 1131 and 1133. Let **r** bound the change of each integer floor coordinate after all wall corrections. For a valid old static support at or below the record, an accepted rail query must have **query height minus old support height ≥ 22.73 − 0.176r**. At r = 26 this needs at least 18.154 of extra height in the query. At unchanged height one axis must change by at least 130. A ledge probe or airborne movement can ask at a different height.
* [FirstAscent](../proofs/FirstAscent.v) considers a move from one passing static support to another. The old support height in [−8192, record] is the Y used for the new floor acceptance test. Both integer coordinates are within ±8192. At r ≤ 129 the four rails are excluded and faces 1407 and 1416 are too far away. The new support can only be on one of the eight faces below. The gain is at most **0.75 + r/4**, including plane rounding. This condition concerns actual corrected coordinates. It does not follow from a speed cap alone.

### Eight cuboids for r ≤ 26

The common Y interval is **(−3940.995849609375, −3933.745849609375]**. X and Z are the integer coordinates of the floor test. Each rectangle encloses a whole set of potentially useful contacts. It can also contain points outside the triangle. These are necessary conditions, with no assumption that a stick sequence actually reaches any particular cell.

| Face | Integer X | Integer Z | JP cells in height band |
| --- | --- | --- | ---: |
| 1389 | −6443 to −6301 | −2561 to −2504 | 6,942 |
| 1404 | −6337 to −5923 | −2653 to −2504 | 22,519 |
| 1405 | −6059 to −5923 | −2672 to −2629 | 2,704 |
| 1406 | −6725 to −6443 | −2561 to −2436 | 15,339 |
| 1408 | −6850 to −6706 | −2488 to −2436 | 6,855 |
| 1411 | −5937 to −5918 | −2678 to −2629 | 461 |
| 1412 | −5923 to −5822 | −2678 to −2610 | 4,778 |
| 1420 | −5824 to −5812 | −2660 to −2610 | 299 |

The [JP calculator](../instrumentation/fast-reset/first_ascent.py) reads the loaded static planes and scans all 1,345,706 triangle and integer-coordinate pairs on these eight faces. Of those, 59,897 are in the height band, all inside the rectangles. This count includes shared edges and ignores floor priority. The actual peak uses the integer query (−5875, −2620). Just one cell farther uphill, (−5875, −2621) on 1412 returns −3940.84814453125. That is a target for a controller search, not an achieved improvement.

**What a global upper proof still needs.** Even with these restrictions, a crossing on one of the eight faces remains possible in the model. The first crossing might also involve a larger corrected step, an elevated query, a missing-floor fallback, a ledge grab, a moving object, an airborne action or another direct change to Mario’s Y. The static theorems do not classify every reachable action transition or every caller of the floor routines. They cannot certify an exact maximum.

## What the new controller tests changed

The calculator always starts at the window. When trials share an opening, it reuses checkpoints generated by that opening. Selected results then run again from the window using only raw pads. No camera setting, velocity, heading or in-course position is supplied.

**At the crest.** The [last-bend search](../instrumentation/fast-reset/climb_last_bend.py) branches after 6698. In one test it tries all 65,536 sticks on 6699 and keeps the remaining five inputs. In another it changes the six sticks together in 24,000 trials, including the baseline. Neither search rises above the record through 6704. There were 4,193 tied samples in the first and 2,966 in the second. Every tie used the same integer cell on 1412. The easternmost tied X was −5875.755859375 and the farthest uphill tied Z was −2620.244873046875, in different trials. The adjacent cell at (−5874, −2620) would also improve the record, to −3940.9677734375. Changing one raw stick on 6699 is exhausted for this suffix. The joint search is a sample.

**Retreat and return.** The [first search](../instrumentation/fast-reset/climb_retreat.py) leaves the climb at 11 different times. It tries 1,408 westward turns. Of these, 1,301 reach the west side and 630 meet the speed and direction filters for six eastward steering choices each. The 3,780 trials include up to 50 more updates after the return. Mario can turn back uphill by as much as 244.959 along Z. None of these returns makes it back to 783 or 784 during the test.

One continuous branch leaves the original pads after 6408, hits 779 on 6482 and returns to 770 on 6506. At 6508 Mario’s slide yaw is exactly +16272, with stored velocity (+36.251, +0.392). He faces +5365. He would need to face −112 to hold the perpendicular offset. This is also much lower than the original charging location, at Z +295.258 and Y −4229.915.

The [delayed-turn search](../instrumentation/fast-reset/climb_delayed.py) changes how long Mario builds downhill speed before crossing. Of 8,208 western approaches, 8,112 hit the west side. The filtered approaches give 22,344 return attempts, with 22,159 east-side arrivals. Among fast contacts with slide yaw +15872 to +16384, the closest perpendicular offset improves from a 4,887-unit miss to **2,829**. The latter case has yaw +15875 and facing +2320. It occurs at Y −4509.860 and Z +3260.931, nearly back in the finish room. No new climb record or perpendicular east contact occurred in these tests.

**Why simply increasing yaw can fail.** The [angle calculator](../instrumentation/fast-reset/climb_lock.py) checks all 65,536 signed facing differences in the ordinary slide update. The exact perpendicular difference −16384 is preserved. All other corrected offsets are at least 513 units away from it. With no intervening reflection or facing assignment, entering that offset for the first time needs a change in slide yaw of at least 513. That is a restriction on slide direction, distinct from the 512-unit limit on facing changes.

For a previous vector with nonnegative X and Z, the calculator also tests all 51 JP arctangent bins with yaw +15872 through +16384. Under the stated component bounds, steering toward increasing yaw cannot supply that change into any of these bins. In particular, for +16272, coming from the higher-yaw side would require at least +16785. The next available JP table heading is +16791. A reflection can change the stored slide direction after facing has been set. That case is outside this calculation.

This last check uses rational arithmetic, with old X at most 100.01, a lateral coefficient of magnitude at most 0.05001, positive normalization multiplier at most 1.002, effective slope push X at most 0.36 and Z at least 0.93, positive common friction and an allowance of 0.51 in the ratio lookup index. At a proposed bin with upper ratio h, the lower bound on the new Z component minus h times the new X component before friction is above 0.74. The code checks the relevant JP floor normals. The component error assumptions and their applicability to every actual movement have not been proved in Rocq.

The delayed turns produced 40,520 sampled updates with eastward X velocity at least 21 and slide yaw between +16791 and +24576. None had the required facing −112. The closest had slide yaw +16801, facing +3824 and velocity (+51.039, −2.035) on 770 at 6634. The heading overshoot is possible. The simultaneous facing still missed by 3,936 units. This count is for updates across the search, including shared inputs, not independent runs.

## Two limits on steering at the east bend

**The sideways alignment.** The [Rocq proof of the facing correction](../proofs/SlideOffset.v) checks the two statements that copy and adjust the facing difference in the JP and US versions of `update_sliding_angle`. For every signed 16-bit starting difference, the generated Clight fragment can execute, and every execution finishes normally with the predicted temporary value. The fragment leaves memory unchanged and produces no events. The game can change the facing by 512, yet the **slide direction** has to change by at least **513** to enter the special alignment for the first time across two ordinary corrections.

Here is why. The difference between facing and slide direction stays put at exactly −16,384. The nearest corrected values from other differences are −16,897 and −15,871. To put Mario exactly sideways on the next update, the slide direction must move by at least the gap. The theorem uses signed angle differences around the circle. It assumes the second update takes the first update’s resulting facing. It does not prove how the game obtains the starting angles, execute the final facing store or cover intervening changes to facing. The 513 limit alone does not rule out a charge.

**Where the next reflection can point.** When the wall brushes Mario, it can push his position back onto the road without redirecting his velocity. [GlanceExit](../proofs/GlanceExit.v) proves a rule for any fixed wall normal. Start with a glancing facing (absolute angle difference 10,922–21,845). If the next slide direction is 10,923–21,845 from the same normal, the ordinary facing correction keeps the contact glancing. This holds on either side of the wall angle.

For wall 1067 the normal yaw is −18,872. Write the incoming slide yaw as a number from 0 through 65,535. If it is between 16,384 and 35,741 and Mario reflects immediately after a glance on the same wall, it must be **at most 24,818**. The reflected yaw is −4,976 minus that incoming yaw. At reflection speed four the JP and US sine and cosine tables give **X velocity ≤ −1.119140625** and **Z velocity ≥ −3.8408203125** across all 529 covered table bins. Mario has to move some distance west while travelling uphill. These are stored velocity components. Movement, rounding and the next contact still determine actual displacement.

The replay at 6700–6701 illustrates this restriction. Facing goes from +25,315 to +24,803, and the reflection leaves stored velocity about (−1.138, −3.835). The theorem does not require this replay’s starting position. It also does not force all approaches to glance first, prove that a collision occurs, or bound every exit from the bend.

## Reproduce the continuous tests

In PowerShell from the workspace root, with the local JP calculator installed and Kieran’s opening in the local movie, run the following. Use a new filename for a fresh export or reuse the existing CSV with the second command. The archive comparison is optional. The export contains the complete controller sequence after the ordinary entry polls. The movie, controller exports and full traces stay local.

```powershell
$pss = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$jp = (Resolve-Path 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe').Path
$tools = "$pss/instrumentation/fast-reset"
& $jp -B "$tools/climb_continuous.py" --movie build/pss-tyler/into1044/fast44.m64 --export "$pss/build/climb-continuous.csv"
& $jp -B "$tools/climb_continuous.py" --pads "$pss/build/climb-continuous.csv" --archive build/pss-tyler/uphill-film/seam2/states.csv
Push-Location $pss
try {
    & $jp -B instrumentation/fast-reset/first_ascent.py
    & $jp -B instrumentation/fast-reset/climb_last_bend.py
    & $jp -B instrumentation/fast-reset/climb_retreat.py
    & $jp -B instrumentation/fast-reset/climb_delayed.py
    & $jp -B instrumentation/fast-reset/climb_lock.py
    & $jp -B instrumentation/fast-reset/climb_west_turn.py
} finally {
    Pop-Location
}
```

The earlier FirstAscent audit passed with Coq 8.16.1 and CompCert 3.15. The new audit includes the combined theorem and both steering proofs. To check the current work from the PSS project directory in Ubuntu, run

```bash
OCAMLRUNPARAM=o=12,i=1048576 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 540 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.SlideOffset slide_offset_checked \
  PSS.Proofs.GlanceExit glance_exit_checked
```

## Earlier climbing bounds and their limits

| Evidence | Highest Y or ceiling | What it covers |
| --- | ---: | --- |
| Recorded climb | −3940.995850 | Sustained butt or stomach slide after the box breaks, with inherited A |
| Local east-bend proof | −3939.062 | The [two stretches on 1067](climb-height.md#bounds-at-the-bend), with their particular entry and travel limits |
| Slow road proof | −3864.375 | Repeated attempts on either side with the 4.5 limit in the strip |
| New road proof | −3877.9145 | Arbitrarily many retreats, including faster slides, under the movement conditions below |
| Prepared wall charge | −3801.578613 | Fixed-camera calculation with a supplied start. No continuous controller replay from the box |

These ceilings apply to different sets of movements. In particular, the new proof does not impose a 4.5 limit, but it does restrict how much a wall or change of slope can help a fast slide. The prepared charge shows why this qualification matters. It gets 139.417236 above the controller record and passes Y −3815, where our [return-flight checks](climb-height.md#if-mario-gets-higher) end. Crossing that line does not settle the star pickup.

## A charge against wall 784

On floor 1404 the slope adds about 0.347 to Mario’s X velocity and 1.054 to his Z velocity before friction. If he moves almost directly into the east wall, steering can cancel most of the downhill motion. The wall keeps pushing him back onto the road, yet he can keep the sideways speed. The trick in the calculation is to hold his facing **exactly 16,384 yaw units below the slide direction**. The game leaves that particular difference alone in `update_sliding_angle`. The facing also makes the collision count as a brush, so the grounded slide keeps its velocity instead of reflecting.

Both columns start at X −5892.947754, Y −4024.189453, Z −1855.626587 on floor 1404. Compare the [recorded sample](../instrumentation/fast-reset/rail783_trace.csv) with the [prepared calculation](../instrumentation/fast-reset/hill_park.cpp).

| Property | Actual sample 6408 | Prepared start |
| --- | ---: | ---: |
| Slide X | +0.000127 | +21.998732 |
| Slide Z | −2.720883 | +0.236229 |
| Slide direction | −32768 | +16272 |
| Facing | +15587 | −112 |

The example assumes an uninterrupted butt slide and camera yaw +10240. The calculator uses the stick dead zone and normalization in `adjust_analog_stick`, the intended yaw in `update_mario_joystick_inputs`, full-strength unsquished inputs, the slide equations and four ground quarters per movement. It keeps the scalar forward speed separate from the stored vector at the cap. The calculator uses the local static collision table and checks the floor beneath Mario. It does not simulate camera motion, all action interrupts, objects or a full game update.

* **Charge for 358 updates.** The first two raw sticks are (73, 23) and (73, 25). The chosen sticks keep slide yaw at +16272. The last movement reaches 100.2763 before the stored vector is capped at 100. Mario has gained 32.711426 in height.
* **Release with (69, 40) for 14 updates, then (80, 0) for 32.** The angle changes, the brush ends and Mario reflects on wall 783 at release update 12. He crosses the road, reflects on 1129 at update 43 and reaches floor 1416 at X −6607.206055, Y −3801.578613, Z −3377.672119. That is the best point of this search, with speed magnitude 8.273326. No extra A input enters the calculation.

The [404-step trace](../instrumentation/fast-reset/hill_park_prepared.csv) gives the raw sticks and calculated movement. It is a conditional test case, not a movie. On the initial ideal-angle search the 18 sampled headings at this position each produced a stick sequence incompatible with every single fixed camera yaw under our radius-80 stick restriction. Reoptimizing over available raw pairs at each step worked for **40 of 64** tested fixed camera angles at the selected starting heading. These counts have no probability interpretation.

## Can the recorded approach start that charge?

The [entry calculator](../instrumentation/fast-reset/hill_entry.py) checks all 65,536 signed facing offsets. During ordinary sliding, facing changes by at most 512 per update, even when the slippery-wall reflection changes slide yaw. From 6408, 6704 and 6733 the minimum turn times to −112 are respectively **31, 50 and 63** updates. Each start also differs from −112 modulo 512. At least one update must snap to alignment or opposition, or another action must change facing.

The specific heading cannot simply be held from rest. For yaw +16272, the arctangent lookup uses index 11. With rounding slack, Z velocity divided by positive X velocity is between 0.01025 and 0.01124. Under the ordinary steering allowances on 1404, if incoming X velocity is at most 20.4, the next Z component exceeds 0.01124 times the next X component before friction. Common positive friction preserves the inequality. This excludes repeating this bin at that speed. It says nothing about entering it from another angle or alternating headings.

**The direct descent from 6733 runs out of room.** Mario has speed magnitude 23.296, mostly along +Z. The exact-rational calculation encloses all steering choices for 28 updates without a reflection on floors 1389, 1404 and 1409. It tracks a lower bound on Z velocity, a bound on the ratio of absolute X to Z velocity and progress along the wall, measured by Z − 0.02765 X. The normals of 783 and 784 only add progress along that axis. After 28 movements the minimum progress is 416.954. The part of the approach at X ≥ −5900 and Z ≤ −1840 allows at most 398.254. An earlier visit cannot meet the facing requirement. A later visit requires reversing some of that progress.

This calculation assumes the ordinary steering and normalization limits below, slope push magnitude at most 1.28 with absolute X at most 0.35 and Z at least 1.05, floor scale at least 0.99, and at most 0.02 lost progress per movement from rounding or corrections. The static calculator checks the slope numbers on these three faces. The travel result is a rational calculator check, separate from the Rocq proof.

The two-stick search starts with recorded motion but uses the same supplied camera heading. It tests 64 directions per phase, holding the first for 1–48 movements on the modeled floors, the second for up to 48 more. Among 78,976 trials from 6408, 183,744 from 6704 and 69,184 from 6733, none achieved the perpendicular offset in the tested entry range. We looked within two units of the radius-50 contact line on 1404 at speed magnitude at least 21 and slide yaw +15872 through +16384. These are search criteria, not proven necessities. The closest fast near-wall heading from 6704 still differed from +16272 by 8,938 units. Counts include shared prefixes.

The next question is whether a previous collision or an action change can set the facing early, before a return to 1404. A longer retreat and a different kind of wall charge also remain open.

## Why the broader ceiling is still conditional

[HillRoute](../proofs/HillRoute.v) lets any action finish a movement with squared horizontal speed at most **20 × (−3879.4 − Y)**. This includes speeds of 101 at Y −4390, 49 at −4000 and 35 at the east peak and 23 at the west peak. These numbers describe the proof’s coverage. They are neither in-game speed limits nor minimum entry speeds. At each sample we use a height h within 0.4 of the measured Y. For a slide, use the stored slide components.

Above that allowance the transition needs supported road samples, the [checked map geometry](../proofs/HillPatch.v) and the following conditions.

* Both supports satisfy the earlier integer floor tests and omit the eight raised rail faces. The starting vector has magnitude at most 101. The real slide comparison uses a normalized stick, the checked friction factor, a lateral coefficient within ±0.05001, normalization ratio from 0.998 to 1.002, per-axis error up to 0.001 and squared speed growth from normalization of at most 0.04. The squared slope push is at most 5.
* Let g be the slope push and p the attempted horizontal velocity. The displacement residual is 20 times the increase in h plus twice the dot product of g with p. Add 0.1 for rounding and subtract 0.95 times the squared slope push. This adjusted residual may be no greater than the squared speed lost between p and the stored response. For a restoration to squared speed at most 16.01, it may use the full squared magnitude of p, with the response within 0.2 of the specified contact plane and at most 0.1 velocity into it.
* Inside the two local rectangles, starting on the road side and attempting to move away at speed at least 0.17 along the normal must leave the velocity unchanged after steering, preserve separation, move each axis by no more than the absolute attempted component plus 0.01, and give a displacement residual at most 0.1.

[HillFuel](../proofs/HillFuel.v) tracks squared speed plus 20 × (h + 3879). An ordinary step cannot increase this quantity under the listed conditions. A boost back to speed four can give it a positive value. For that to happen the sampled height must fall between −3880.3 and −3878.5. The map proof checks both JP and US lists of 1,126 triangles. It confines these boosts to two rectangles. The east one is X −5786 to −5776 and Z −3000 to −2981. The west one is X −6772 to −6760 and Z −2885 to −2865.

Every steering choice in the model then moves away from that wall for the next six east or seven west updates, unless an earlier movement already returns to the general allowance. The quantity falls by at least 2.7 or 2.3 per update respectively, enough to consume the entire 16.01 boost. Accounting separately for the restoration update [tightens the result](#testing-the-ceiling-against-controller-histories) to **Y ≤ −3877.9145** at all modeled samples for arbitrarily many attempts. The proof does not give a trajectory attaining this value.

The [independent calculator](../instrumentation/fast-reset/hill_window.cpp) tested 936,000 east and 1,123,200 west supplied starts, totaling 13,478,400 updates. None recontacted the wall in its window. The 83 saved slide observations in three climb traces all met the general allowance. The traces are sparse. They do not verify every intermediate update.

**Where the prepared charge differs.** On charging update 190 it first exceeds the general allowance at Y −4013.333252 and speed 51.88063. With h measured on the road plane the tracked quantity rises by 28.536 in one update. Mario retains the sideways velocity that the wall prevents him from spending on displacement. This violates the ordinary response condition and explains why the ceiling cannot be presented as a universal maximum.

## Earlier low-speed result

**What does 4.5 mean?** We chose this speed cutoff to cover ordinary reflections that bring Mario back to speed 4. If a movement in the strip finishes faster than 4.5, the proof stops applying to that attempt. The game can still make the movement. In the [calculator sample](#what-happened-to-the-faster-movements), some faster movements carried Mario toward the next bend, but every one took him to a lower point on the slanted road.

Even at the conditional ceiling Mario would be 49.375 units below Y −3815, the upper end of our [earlier road and flight checks](climb-height.md#bounds-at-the-bend). A higher climb within this family therefore stays in the region covered by those checks, provided the return meets their separate movement conditions. The rail grab is still a distinct possibility.

## Three measurements of the climb

The two branches give different net gains because the two landings differ. Both replays start from the normal PSS window after the established castle setup, use Kieran’s opening and hold A without another press. The box breaks on sample 4245. The waiting star stays in the level.

| Start | Start Y | Peak sample | Peak Y | Net gain |
| --- | ---: | ---: | ---: | ---: |
| [Butt slide, landing 4457](../instrumentation/fast-reset/glance1067.csv) | −4581.456055 | 6704 | −3940.995850 | 640.460205 |
| [Stomach slide, landing 4458](../instrumentation/fast-reset/rail783_trace.csv) | −4582.698730 | 6709 | −3940.995850 | 641.702881 |
| Measured from the room floor | −4587 | Either | −3940.995850 | 646.004150 |

The first two durations are 2,247 and 2,251 updates. The difference in peak height is zero. From the same room floor, the new ceiling permits a total rise of **722.625**. Only **76.620850** separates it from the highest controller replay. Relative to the two landing heights it permits 717.081055 and 718.323730 respectively.

## Why coming back does not guarantee a better wall hit

A wall brush can push Mario back onto the road. A reflection can also restore his speed to four. A small retreat is worth considering if it lets Mario hit the next wall at a better angle.

The earlier investigation compared two bounds.

* The [local calculation on 1067](climb-height.md#bounds-at-the-bend) caps one particular two-stretch approach at −3939.062. It assumes an entry box, two travel budgets and particular floor choices. We already know that a supplied parallel alignment can escape it.
* The low-speed result looks farther up the road, from Z −2925 toward −2960. It allows a fresh attempt from either side after a retreat. It never sets a maximum number of wall contacts or attempts. The price is a looser ceiling and explicit restrictions on movement in that strip.

On the east near 1066/1067, the road under Mario is on the part of the bend that slopes away from the railing. The same problem occurs on the west near 1128/1129. The proof checks both maps and the actual table-derived slope components. The component into the nearby wall gets at most −0.6 from the slope. Steering, renormalization and rounding can add at most 0.25 on that axis under the assumptions. The velocity toward the wall therefore either falls by at least 0.33 per update or points away by at least 0.17.

The proof compares the remaining gap to the amount Mario can still move toward a wall. Sufficient separation stays sufficient on the following update. A qualifying reflection also leaves him separated. This prevents another such restoration on the same pass through the strip. Glancing contacts are allowed before separation. On leaving and coming back he gets a fresh allowance.

In parallel the proof tracks the velocity toward negative Z. The slope subtracts at least 23/16 on that axis. Under the same steering bounds Mario loses at least one unit per update or is already moving back at two or more units. Combining the two estimates gives **Z ≥ −2960** at the checked ground samples. The static floor survey gives Y ≤ −3864.5 on the triangle planes, with a further 0.125 allowance for the binary32 floor height.

## Assumptions of the low-speed proof

[ClimbRoute](../proofs/ClimbRoute.v) starts on a supported lower-road sample with Z > −2925 and Y ≤ −3101. Each ground sample uses an upward JP or US triangle passing the horizontal floor tests, with horizontal integer lookup errors below one, Y ≥ −8190 and no more than 100 units of rise per transition. The eight raised rail triangles in [ClimbRoad](../proofs/ClimbRoad.v) are excluded. Outside the strip the proof imposes no particular direction or speed except on entry.

* Each crossing into the strip ends at Z ≥ −2930.5. The stored slide vector at entry and at both ends of a strip movement has magnitude at most 4.5. This is a bound on the two slide components, not the signed forward-speed display.
* The two steering operations use the same normalized stick, the checked loss factor and the slope of the selected floor. The normalization ratio is in [0.998, 1.002]. Residual error before friction is at most 0.001 per component.
* The movement comparisons in [ClimbTrip](../proofs/ClimbTrip.v) allow loss of up to 6.5 units of clearance per poll, and forward travel beyond the computed uphill component of at most 1.35 with a possible contact or 0.2 without one. Cancellation or downhill motion can cost zero. A reflection must have a possible contact and leave inward speed at most 0.1 at a nearby wall. The exact gap, contact, no-hit displacement and rounding conditions are in [ClimbLimit](../proofs/ClimbLimit.v) and [ClimbBand](../proofs/ClimbBand.v).
* [ClimbBarrier](../proofs/ClimbBarrier.v) checks the planes of the four walls, both static lists of 1,126 triangles, and the game’s direction tables. The proof uses the generated wall restoration and slide source checks. It does not derive the per-poll conditions from every execution of the game.

A faster entry, temporary acceleration above the bound, a different impact, airborne motion, a rail grab or a change of action can take a route outside this result. The [conditional grab at sample 6569](t11-return.md) is well before the strip. The new result leaves that possibility open.

## What happened to the faster movements?

The [calculator](../instrumentation/fast-reset/climb_barrier.cpp) sampled three Z rows, ten wall distances, three starting speeds, all 4,096 direction bins, neutral and nine full-stick relative directions on each side. These are hypothetical starting positions and velocities. The scanner compares a brush and, for a last-quarter contact, a possible reflection. It does not establish which controller histories can supply them.

| One-poll test | East | West |
| --- | ---: | ---: |
| Movements | 3,686,400 | 3,686,400 |
| At least one wall push | 480,894 | 462,244 |
| Non-reflected result above 4.5 | 1,249,332 | 1,226,940 |
| Of those, moved toward negative Z | 93,978 | 0 |
| Of those above 4.5, gained actual floor height | 0 | 0 |

All 93,978 east-side cases that advanced in Z also moved sideways onto lower ground. The largest advance along negative Z was about 1.673. Even the smallest height loss in this group was about 0.017. None ended in a last-quarter contact. This is why Z alone cannot score a climb. No sampled movement contradicted the checked wall or error tests. This finite experiment cannot exclude a faster multi-poll route.

## Can Mario turn around as soon as he slips?

**Both recorded climbs lose height immediately after their peaks.** On the next update Mario slides from triangle 1412 onto 1409. Ten updates later, even the best fixed stick leaves him 5.792236 units lower. A later attempt would have to win that height back before it could improve the record.

The [JP replay check](../instrumentation/fast-reset/crest_return.py) starts from each controller peak with A still held. It tests each of the 65,536 raw stick positions, keeping it fixed for ten updates. In all 131,072 continuations Mario stayed in his original slide action, on 1409 after the first movement. The [recorded measurements](../instrumentation/fast-reset/crest_return.csv) agree on the best heights for both branches.

| After the peak | Best Y with a fixed stick | Height lost |
| --- | ---: | ---: |
| 1 update | −3941.149902 | 0.154053 |
| 5 updates | −3942.741943 | 1.746094 |
| 10 updates | −3946.788086 | 5.792236 |

[The interval calculation](../proofs/CrestMotion.v) allows the controller direction and strength to change each update. It starts at either peak with the observed slide vector (−1.325775, −0.605592). It uses the 1412 slope once, then the 1409 slope. [The local theorem](../proofs/CrestReturn.v) checks the two slope vectors against both maps and evaluates the height bounds on 1409 at the possible integer floor coordinates. Each of the ten sampled heights there is below the peak. By the tenth movement Mario has retreated over 40 units in Z and is at **Y ≤ −3945.77**, at least 4.774 units lower. The bound allows a changing stick and rounding slack. It does not predict that this exact height is attainable.

This short calculation has **no 4.5 speed cutoff**. It assumes the same ordinary steering and rounding allowances as above, with each position change equal to 98–100% of the corresponding new slide component plus at most 0.01 error in either direction. The enclosing rectangle clears the two nearby railing planes by at least 52 units where their Z ranges apply. The proof checks that 1409 passes the horizontal tests. It assumes uninterrupted sliding, without an intervening correction, action change or competing floor. A different approach to the peak or a turn farther downhill remains open.

## Can Mario climb the west wall facing the other way?

**We can get the facing, but this attempt lands too far out.** The original [west climb](west-bend.md) had Mario facing west at the wall. The ground-step code checks the angle between Mario’s facing and the wall normal. Facing away can also pass the reflection test, provided the movement actually brings Mario into contact. We tried to separate his facing from his direction of travel on the jump kick.

The [JP replay](../instrumentation/fast-reset/west_turn.py) uses the west climb through 4445, then [43 recorded controller inputs](../instrumentation/fast-reset/west_turn.csv) with inherited A. Mario hits wall 773 on 4455 and stops on 4457. After turning east he jump kicks on 4475. He lands on 778 on 4485 facing +16108, only nine yaw units from the requested +16099. His stored slide vector is (+10.8704, −9.7002), so he is still travelling east as well as uphill. At X −6593.1655 he is **225.8345 units east** of the straight west-wall contact line at X −6819. The next three butt-slide movements increase the gap. The box’s child remains present throughout.

The fixed inputs reproduce the observations through 4488. This branch never tests a sustained climb facing away from the west wall. It leaves the highest controller result and the two proof bounds unchanged. There is no new Rocq exclusion here.

### A slower turn near the west wall

The [new controller replay](../instrumentation/fast-reset/climb_west_turn.py) follows the window opening, the west approach and the turn through 4458. Mario breaks the box on 4245. The checker follows its child from 4254 to the end of this branch. Twelve small stick inputs turn Mario while keeping his walking speed down to +0.566 on 4470. B with inherited A then starts a jump kick on 4471.

| Landing on floor 778 | Sample | X | Z | Facing | East of X −6819 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Earlier turn | 4485 | −6593.166 | 3990.262 | +16108 | 225.8345 |
| Slower walking turn | 4481 | −6801.361 | 4051.094 | +17577 | 17.6387 |

The new landing is **208.196 units closer** to the straight west wall. It also changes the approach. Mario goes into a stomach slide on 4482, then reaches X −6804.119 facing +16553 on 4483 with no wall push on either update. This is where the test stops. The [later controller runs](west-rhythm.md) change the turn and jump kick to land directly on the contact line. Alternating missed contacts with reflections does carry the needed facing to 785.

## Reproduce

The earlier selected audit passed with Coq 8.16.1 and CompCert 3.15. All 213 modules were connected to the main theorem. It used six allowed foundations. ClimbRoute and HillRoute each used four. These checks leave the movement assumptions and controller reachability to be assessed separately.

Use the established PSS project directory. Run the calculator in Ubuntu-24.04 and the proof audit in Ubuntu with the usual memory cap.

```bash
node instrumentation/fast-reset/t11_static.js
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static instrumentation/fast-reset/climb_barrier.cpp -o build/t11-static/climb_barrier
(cd build/t11-static && ./climb_barrier)
python3 -B instrumentation/fast-reset/hill_entry.py
for name in hill_window hill_park
do
  g++ -std=c++17 -O2 -ffp-contract=off -Ibuild/t11-static instrumentation/fast-reset/$name.cpp -o build/t11-static/$name
done
(cd build/t11-static && ./hill_window && ./hill_park --csv)
cmp build/t11-static/hill_park_prepared.csv instrumentation/fast-reset/hill_park_prepared.csv

OCAMLRUNPARAM=o=12,i=1048576 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 360 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.ClimbRoute climb_route_checked \
  PSS.Proofs.HillRoute hill_route_checked
```

To repeat the JP comparison with the existing Wafel runtime and movie, run this from the workspace root.

```powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$f/crest_return.py" build/pss-tyler/into1044/fast44.m64
& $jp -B "$f/west_turn.py" build/pss-tyler/into1044/fast44.m64
```

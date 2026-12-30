# Can we turn the 8.097 pass into a pickup?

**The run gets Mario directly under the yellow box. I couldn't get him there high enough in an action that accepts Z.** The [recorded controller route](../instrumentation/fast-reset/near-pound.md) takes 1190 → 1037 → 1190 and presses Z on 3715. That lands Mario on 1033 and spends his +272.949 forward speed. On 3977 he slides across floor 1805 at +66.599, just 8.097 units from the center in XZ. The measured ending agrees for inherited A and released A. No new A press is needed for that pass.

[BBMaths’ low pickup target](box-star.md) needs Mario's feet at Y −4424 or higher, below −4370, just before the ground pound. His feet are at −4484. The target also needs a suitable action and the ordinary box and star timing. The 60-unit gap is the deficit **before pressing Z**. The box itself is still 114 units above the top of his standing hitbox.

## What can he do on the platform?

The [height and Z check](deck-pound.md) gives exact movement windows for the ordinary arcs, tests the live input branches in JP and US Clight and compares the pass to a recorded successful freefall from a supplied rebound.

| Candidate | Best height or movement in this test | What stops it |
|---|---|---|
| Jump kick or grounded speed dive | Rises 60, reaching −4424 | Neither has a direct airborne switch to ground pound or freefall. |
| Forward or backward rollout | Rises 128, reaching −4356 | Can hit the box from below. Still 31 short of the settled star, and the rollout ignores Z. |
| Ordinary airborne butt slide with one rebound | Rises at most 32, reaching −4452 | Misses the low target by 28 even if we grant immediate Z. |
| Slide kick with or without a rebound | Rises at most 42 under the [proved deck bounds](../proofs/DeckPound.v) | Misses by 18. The first rebound also resets its timer. |
| Punch off the edge carrying +26 upward speed | Freefall accepts Z. Height works on updates 3–11 | The nearest drop requires over 203 units inward. The stationary punch screen allows at most 186.270. |

The [edge calculator](../instrumentation/fast-reset/near_lip.md) checked 5,921,272 finish-room floor queries. The nearest drop over 100 is at integer X −6385, Z 6090. In the proof I gave Mario extra room for truncation. He still needs over 201 along one axis. The fixed-facing steering model gives less than 201 in eleven movements. It allows forward help up to 10 initially and grants every direction in a slightly enlarged analog stick circle. A faster release moving outward with the same outward facing has no initial forward help on that axis. A wall correction, a facing change, a closer drop or an inward release outside these bounds needs a separate check.

## Why starting the slide earlier is hard

An airborne butt slide can steer. To take the ordinary timer exit to freefall, Mario must complete at least 30 movements and be **more than 500 above the selected floor**. That second condition matters.

* A fresh slide launched with zero vertical speed loses at least **255** by the first possible exit, even with one favorable rebound. The relaxed bound is attained by allowing a 79-unit snap on movement 15 followed by 15 more movements. We have no evidence that the course gives him that rebound.
* The lowest ordinary static floor is −4587. He must therefore still be above −4087 when the test runs. Allowing two units for height error, the launch support must be **above −3834**. Sample **3878** is the last recorded start above that threshold. That is a necessary height test, independent of horizontal speed.
* A selected death plane at −8191 could satisfy the gap check earlier in the flight. Even then, he still has to survive the timer. All 3,037,375 truncated static queries around the low pickup region selected 1805 or 1808 at −4484. A normal floor query at the box gives at most 114 of gap.
* A slide kick loses at least 510 without a rebound by movement 30. If it rebounds, the timer starts over. The best relaxed height change at its next eligible test is −479. From the final decline at or below −4034 that leaves him at or below −4511, including two units of slack.

## How much speed would the earlier road need?

The [launch calculator](../instrumentation/fast-reset/near_bounce.md) checked the 51 grounded supports in the recorded descent from 3730 through 3956, plus neighboring 1659. It grants every point of each triangle and ignores the need to line up X. It gives away the distance before Z −1300 and through the entrance from 4000 to 4700. A static wall calculation checks the positive Z pushes in these height ranges. The proof takes net progress including corrections as a premise.

| Start | Airborne movements available | Necessary launch speed |
|---|---:|---:|
| Y ≤ −3135 and Z ≤ −1300, allowing 0.16 speed gain per update | ≤50 | >+118.3 |
| Same region with the calculator's 0.153 gain | ≤50 | >+118.4785 |
| Y ≤ −3345 and Z ≤ −1300 with 0.153 gain | ≤48 | >+123.814 |

These are necessary lower bounds under the given allowances, with 34 free departure units and two extra per movement. They do not establish a working angle, an edge or a landing. The [second-slide proof](../proofs/SlideCarry.v) puts the next launch below +118 when a preceding grounded slide capped its vector and the ordinary rotation, slope and drag hypotheses hold. The new proof combines those statements. **All 76 recorded positions on 3822–3897 are inside the first region.** The coordinates alone do not establish a cap on every preceding update.

On **3831, floor 1446**, Mario is at Y −3345.974 with +101.931. Even granting another 11 at departure leaves him more than 10.882 short. This was the smallest speed deficit at the recorded positions. Starting at the highest vertex on that triangle buys two more movements. It still misses by over 277 in the calculator's downhill coordinate with the measured speed allowance. For the final seven supports and 1659, even 160 per air movement is insufficient for the timed slide with the same 34-unit departure allowance.

## What remains open

I would change the approach **before spending the +272.949 speed on sample 3715**. The centered continuation without Z also fails. A useful change has to keep the speed, clear the rail and reach an action that can ground pound. Another candidate is a fresh launch before 3822 with a different speed history. Further steering on the same low, capped approach cannot close the measured deficits under these assumptions.

[NearFinish.v](../proofs/NearFinish.v) checks JP and US generated action syntax, static mesh inequalities, the gravity and timing bounds, and conditional exclusions. The proof is included in [MainTheorem.v](../proofs/MainTheorem.v). The input trace, the detailed wall and floor scans, the 42-unit slide-kick height and the tighter 186.270 displacement are calculator evidence. The movement bounds assume ordinary gravity, the specified number of rebounds, the stated rounding and displacement allowances and no unmodeled action or object intervention. A new timer reset, exceptional floor selection, a separate route above the box or returning later for the spawned star remains open. No new emulator run was used.

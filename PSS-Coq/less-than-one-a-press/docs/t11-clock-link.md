# Which arrivals could feed the 1033 finish?

**Aim for the velocity vector. A stale slide angle is negotiable.** The [100-speed targets](t11-clock-cover.md) and [two cheaper targets](t11-clock-edge.md) all accept the same 16 incoming facing angles. An ordinary airborne butt slide can refresh the velocity before landing and the landing on 1033 automatically starts a fresh slide. The [full arrival check](t11-arrival.md) excludes the ordinary approaches to this patch in that action under its movement assumptions. A freefall landing uses a different action sequence.

## What can vary

We keep the exact successful X/Z masks at each tested speed. The full rectangle enclosing them spans X 680.3255615234375 through 680.3568115234375 and Z −5775.45703125 through −5775.39453125. All positions select 1033 at Y −2348.819091796875. The older, larger search rectangle includes failures.

* Keep the positive speed and the stored horizontal components equal to that speed times the game sine and cosine at the incoming facing. Any facing from −13872 through −13857 supplies identical products.
* Keep A held without pressing it again. At the first uncapped butt-slide update, give full stick with intended yaw minus **stored slide yaw** between +3152 and +3167 modulo 65536. With camera +992, the earlier stored −14480 uses raw (−118, −52). If stored yaw equals facing −13863, raw (−122, −62) works instead. The two give exactly the same launch. A matching stick exists for all 16 equal-yaw cases at this camera and for 63,464 of 65,536 camera-to-stored offsets overall. The later raw inputs still assume their original camera sequence.
* The [calculator](../instrumentation/fast-reset/t11-clock-alias.cpp) compares all full-strength turn bins and faces capable of ending with this same slide vector, speed and facing −13800. Matching fixes the slide direction, and facing can approach that direction by at most 512, so the inverse scan checks that whole interval including its endpoints. Across 102 prices the 1,632 matches are exactly the 16 faces and one turn bin each. Other programs, non-full sticks and different post-slide vectors are separate questions.

## The last four possible quarter-steps

Horizontal intervals below are rounded **outward**. Each row describes the possible starting position of a final ordinary airborne movement landing on the stated quarter. It is also the corresponding intermediate position for paths starting earlier. The calculator accepts any speed from +268.1954345703125 through +268.25 for this inverse step. Some values in the interval have no verified finish.

| Quarters before landing | X | Z | Support | Height still needed to 1033 |
| ---: | ---: | ---: | --- | ---: |
| 1 | 745.439–745.484 | −5791.453 to −5791.386 | 1504 | 93.758 |
| 2 | 810.552–810.611 | −5807.449 to −5807.377 | 1504 | 83.163 |
| 3 | 875.666–875.739 | −5823.444 to −5823.369 | 1504 | 72.569 |
| 4 | 940.780–940.866 | −5839.440 to −5839.361 | 1504 | 61.974 |

A fresh ordinary slide departure with zero vertical speed cannot land here in one movement. It would have to start no higher than the landing for a floor snap, yet strictly more than 100 above its own support. All four gaps are too small. Likewise, a rebound on the immediately previous movement would start at the 1504 height. With at most +37.5 vertical velocity it cannot clear the mandatory lower wall probe described below. A longer approach requires its own backward calculation.

### Why an ordinary last wall push cannot rescue this

The [last-contact check](../instrumentation/fast-reset/t11-clock-link.cpp) works from the end. The last push, if any, must end in one of these boxes or the 1033 target. At each step we invert all wall lists in the static slide geometry, allowing every combination of possible contacts in game order. The checker uses the original query position for all contacts within a probe and accumulates the rounded offsets. It branches on binary32 intervals, rejecting an undecidable singleton as a check failure. No cap on total horizontal correction is imposed.

* The destination support test requires the pre-snap Y to be in (−2427, −2348.819091796875]. The body and wall checks here extend all the way through Y of the rail plus 101. No static probe of offset/radius 150/50, 30/50, 60/50 or 30/24 can finish a push inside the target.
* Without a push, the final lower air probe would hit 1034 at Y ≤ −2381, forcing the crossing above that. The preceding quarter must then start above −2391. The same test one quarter earlier, when it was itself an air quarter, forces Y > −2363.25. For a one-movement rebound, a landing on the first quarter cannot clear the first threshold and landings on quarters 2–4 cannot clear the second.
* Continue backward allowing 9.38 upward and 18.76 downward per quarter, including rounding. The remaining earlier quarters have no possible last wall contact either. The two pre-input body probes are also included at every possible movement start. The argument assumes a regular, uncancelled flight with a constant horizontal vector during the movement, vertical speed between −75 and +37.5 and ordinary static floor lookup.

## What a different action could do

**Airborne butt slide.** In `mario_actions_airborne.c`, `update_air_with_turn` refreshes slide velocity and horizontal movement together from the new facing. It can leave an old stored slide angle. At the destination, normal Y is 0.970958948, below the rebound threshold 0.9848077. Even a first landing here goes straight into butt slide. The preceding airborne timer must still allow the movement. Its diversion into freefall needs both a timer above 30 and height more than 500 above support at the start of that update. The four possible 1504 cells are too close vertically for that test in this regular final movement. Earlier updates remain a separate requirement.

**Freefall or another ordinary landing.** The freefall handoff itself works with inherited A. Use no new B or Z on the last freefall update. In `mario_actions_airborne.c`, `act_freefall` calls `common_air_action_step`, which updates the air vector before the step. A regular landing sets `ACT_FREEFALL_LAND` provided Mario avoids a forced hard landing. PSS has slide terrain, so he cannot get stuck as on snow or sand. Floor 1033 is slippery. A hard landing requires both vertical velocity below −55 at the damage check and rounded fall height above 3,000. A peak Y at most +651.180908203125 suffices to avoid that interruption.

On the next update, 0.2923717 ≤ normal Y < 0.9998477. In dry PSS this passes the slippery check and avoids the very-steep exit. With no external interruption, `common_landing_cancels` in `mario_actions_moving.c` chooses sliding before ordinary landing acceleration. Floor yaw −24864 is within a quarter-turn of every target facing, so `set_mario_action_moving` selects butt slide. No extra grounded update uses up the uncapped vector. Stored yaw can be stale as described above.

The [freefall calculation](../instrumentation/fast-reset/t11-clock-free.cpp) gives a separate final-input restriction. To arrive with the exact scalar **and** both aligned components, the last movement must use neutral or controller direction relative to facing in 0 through 15 or −32768 through −32753. Even allowing the smaller squished stick coefficient, the smallest nonzero lateral change to the Z component is 0.000003636983. Half the spacing of the target binary32 component is only 0.000001907349. This rules out hiding sideways input in rounding. The position, face and wall checks above still apply for that last regular movement. Earlier freefall movements can have lateral velocity.

| Speed after last air input | Previous speed at full forward | Neutral | Full back |
| ---: | ---: | ---: | ---: |
| +268.246978759765625 | +268.09698486328125 | +269.59698486328125 | +271.09698486328125 |
| +268.25 | +268.100006103515625 | +269.600006103515625 | +271.100006103515625 |

Those axial extremes require the necessary intended yaw to be available from the camera. Neutral is available regardless of camera. All possible magnitudes for this 100-speed target are enclosed between +268.09698486328125 and +271.100006103515625 by monotonicity of the positive-speed drag and acceleration operations. The table is a necessary price calculation, not a history reaching it.

**Walking, braking and deceleration.** Walking can convert before moving. Outside first person, deceleration checks sliding before its ordinary loss of one speed unit. Braking can call `check_common_action_exits`, which tests off-floor before walking and can route full stick through walking. A crouch slide also has a direct slippery-floor exit. None of these early exits gives Mario extra height. An earlier ordinary completed slide update caps the stored slide components to a vector of length about 100. The uncapped movement velocity by itself will not supply the required incoming slide vector on the next update.

There is a stronger geometric problem with an ordinary supported approach. For any last accepted grounded quarter with that aligned velocity and a correctly snapped starting floor, the [ground calculation](../instrumentation/fast-reset/t11-clock-ground.cpp) inverts the normal-scaled step separately for all 467 floor triangles in the static table. To end supported on 1033 the starting Y must exceed −2427 for floor selection, while staying at most 100 above the target. The wall calculation already excludes a final contact correction in that band. Only five triangle/cell choices survive the horizontal test. Two are far above the slide, one is the death plane, and the two road choices are **1504 at −2442.7561 and 1511 at −2442.8347**. Even the higher one is over 15.75 too low. This rules out the direct snapped ground transfer at this velocity, including a direct transfer followed by one of the above action changes. A velocity change after the movement would need its own calculation.

**Elevated or remote start.** For an already active first uncapped slide, the interval from Y −2348.819091796875 through −2263.9736328125 gives the same position after one quarter. Mario steps onto 1029 at integer X 616 or 617. The respective heights are −2363.9736328125 and −2363.698974609375. The 100-unit departure test is strict, so at the lower cell's threshold both still snap. A starting height already over 100 above 1033 is also over 100 above either of those two floor heights. With the same unobstructed first-quarter geometry this leaves immediately, too early for the quarter-four launch.

The usable elevation is only a tolerance. An accepted ordinary airborne landing snaps Y to the selected floor. A regular ground quarter ending in the usable band does the same. Pre-input body probes cannot create that elevated arrival by shoving Mario sideways, as the last-contact test includes both probes in this band. The [remote-sliding rule](remote-slide.md) explains how slide selection can occur before an off-floor exit. It does not itself change Y. Unusual action interruptions, withheld position updates, other vectors and independent starts on different supports have not been ruled out.

The terminal no-contact test works on wall corrections directly. On earlier freefall movements a lower-only wall deserves special treatment. In `perform_air_quarter_step`, a failed ledge-grab check can return the ordinary no-event status before the usual blocking-wall test. A route analysis that assumes every head-on contact interrupts the action cannot automatically extend to those movements.

## Proof boundary and reproduction

[ClockLanding.v](../proofs/ClockLanding.v) checks the generated JP and US velocity stores and the absence of direct slide-yaw writes in the matched functions. It also checks the 1033 mesh height and slope and uses the real sine and cosine lookup for −13863, binary32 multiplication, quarter additions and truncation to prove the four predecessor cells. For a correction-free leg at +268.195 through +268.25, every prior cell has 1504 as the local road and the gap is strictly below 93.76. Its 100-unit takeoff comparison fails at the rail Y. The static calculator supplies the wall inversion, floor lookup comparisons, additional matching yaw values, action interpretation and ground inverse separately. The result does not establish gameplay reachability or an unrestricted exclusion.

From the PSS proof project, with the [static calculator tables](rail-all.md#reproduce-the-result) present, run

```bash
f=instrumentation/fast-reset
for n in t11-clock-link t11-clock-alias t11-clock-ground t11-clock-free
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$n.cpp" -o "build/t11-static/$n"
    (cd build/t11-static && "./$n" ../../instrumentation/fast-reset/t11-waiting.csv) > "build/$n.txt"
    diff -u --strip-trailing-cr "$f/$n.txt" "build/$n.txt"
done
bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/ClockLanding.vo
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh --build-timeout 1500 --assumption-timeout 1500 PSS.Proofs.ClockLanding clock_landing_checked PSS.Proofs.RailCut rail_cut_checked
```

The joint selected audit passed. Each selected theorem used four allowed foundations. All 250 modules were present in the main import closure. The audit checked those two declarations for assumptions, not the complete capstone declaration.

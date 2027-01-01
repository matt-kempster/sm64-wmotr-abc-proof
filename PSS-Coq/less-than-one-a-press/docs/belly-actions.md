# Getting onto Mario’s stomach before the uphill rail

**All 67 of the original east-side opportunities now have a controller route in stomach slide.** Mario still needs a drop. On the measured paths he is sliding with his feet exactly on the road, even where every raw stick would fit the grab geometry in freefall. The west paths already used stomach slide. They face a separate [wall contact problem](ledge-histories.md).

The JP controller histories start at the PSS window warp with A already held. The box breaks at 4245 and the child star is present from 4254. No prepared action or position enters these comparisons.

## Choose the slide before the climb

The relevant turn happens at the bottom. Delay the east jump kick by one update. Walk at 4447 with stick (72, 30), then press B with neutral stick at 4448. Moving punch sees held A and starts a jump kick. The kick itself cannot grab the rail. It lands in the grounded action `ACT_FREEFALL_LAND`. The game chooses the slide on the next poll.

| Controller history | Jump kick starts | Landing sample | Facing on landing | First sliding sample | Action and facing after that update |
| --- | ---: | ---: | ---: | ---: | --- |
| East original | 4447 | 4457 | +16099 | 4458 | Butt +16099 |
| East belly | 4448 | 4458 | +16611 | 4459 | Stomach +16099 |
| West 183 | 4478 | 4488 | +16713 | 4489 | Stomach +16201 |
| West 204 | 4485 | 4495 | +16692 | 4496 | Stomach +16180 |

Why can the first two end with the same facing? The landing floors 782 and 778 point downhill at yaw zero. In `mario.c`, `set_mario_action_moving` resolves `ACT_BEGIN_SLIDING` by testing the signed 16-bit difference between floor yaw and facing. Strictly between −16384 and +16384 gives butt slide. Equality and everything outside gives stomach slide. The sign of forward speed and the stored slide yaw do not enter this choice. The next `update_sliding_angle` can change facing by 512 while preserving the choice. Using the *post-update* facing to infer the action would miss this route.

The [controller comparison](../instrumentation/fast-reset/belly_inputs.py) then changes the belly route’s stick at 6302 from (−50, 109) to (−49, 109). The original east motion repeats five samples later in stomach slide. All 405 main samples from 6305 through 6709 and 1,143 samples across 13 branches match in position, velocity, facing, slide components, slide yaw, camera yaw, floor, wall and recorded pushes. Only the measured movement fields are being compared. The action and timing differ.

## Which opportunities changed?

The [original scan](ledge-histories.md) asked if a ledge-enabled fall starting with the measured movement could catch a rail. A full window means all 65,536 stick pairs fit. A window counts one history and sample, so branches can repeat positions.

| Original action | Near-rail samples | At least one stick fits | Full windows | Stomach-slide access |
| --- | ---: | ---: | ---: | --- |
| Stomach slide | 1,580 | 387 | 21 | Already present |
| Butt slide | 1,232 | 529 | 46 | Five samples later on the matching route |

The 21 original stomach windows occur at 6682–6684 on `brush784_trim`, `brush784_pair` and `brush784_early`, and at 6682–6685 on `turn784_trim_gain`, `turn784_least_gain` and `cross779_belly`. In 16 windows every projected grab reaches 982, in four every grab reaches 981, and one straddles the seam. None is a recorded grab.

The [earlier-fall calculation](ledge-lead.md) also distinguishes these groups.

* At the 21 original stomach windows, targeting the same hand position on quarter five from one update earlier always travels too far along the wall. Even the smallest excess is 0.847 units. On quarter nine from two updates earlier, feet would be at least 1.205 units below the lowest road in the target. This tests the specified timing only. Some of the projected falls would catch a ledge sooner.
* All three earlier approaches that survived came from the original butt slide group. The corresponding stomach samples are **6688 and 6689** on `turn784_charged_gain`, and **6743** on `steer784_streak`. The respective next sticks (−7, −79), (16, −72) and (32, −68) keep Mario in grounded stomach slide. The missing transition is now the same for all three.

The new controller sweep tried every stick with A alone at each of the three earlier starts. All 196,608 outcomes kept Mario on 1404 in stomach slide. At the 46 transferred windows, 13 sticks paired with all eight B, Z and C-up combinations gave 4,784 tests with inherited A held and 4,784 with A released on that poll. No departures occurred. The [original scan](ledge-histories.md) had also found no departures in 2,184 held-A button probes at the other 21 windows. Only the three earlier starts have this new exhaustive single-poll stick check. Multiple input changes before them remain a separate question.

To check the split, reproduce the two linked calculations in `build/t11-static`. Sum `pairs` in `ledge-histories.csv` by route and sample, then join to the action in `ledge-observed.txt` on that key. The stomach action is `0x008C0453`, butt is `0x00840452`. For the timing margins, restrict `ledge-lead.csv` to those 21 route and target keys. Minimize `runLo − goalHi` at n = 1 and `minRoad − yContact` at n = 2.

## Where a drop could still come from

The following is a source review of the ordinary dry, unladen climb. It does not certify all possible actions or rails. The [Rocq follow-up](belly-interrupt.md) checks the ordinary stomach-slide branches and the pre-action guards.

* **Turning against a wall.** In `mario_actions_moving.c`, `common_slide_action` can reflect the slide velocity on a slippery wall. It does not repeat the initial slide choice. Butt slide needs a fresh A press for its jump. Stomach slide allows B to roll out once its timer reaches five only with `INPUT_ABOVE_SLIDE` clear. Both actions skip the ordinary low-speed stop while the floor counts as a slope. On slide terrain a floor normal Y below 0.9998477 suffices for both slope and slipperiness.
* **Losing the floor.** In `mario_step.c`, `perform_ground_quarter_step` needs a floor more than 100 below Mario after wall corrections, with room under the ceiling. It keeps his old Y and records the lower floor. Stomach slide then sets freefall for the next poll. Any direct exit of this kind must end with that height gap. Every measured window instead ends at floor height. Another poll can move Mario back over the road, so a search must include the intervening wall corrections.
* **Changing the action before takeoff.** A walking B dive needs forward speed at least +29 and processed stick magnitude above 48. It can land in dive slide, which also selects freefall on a drop. Start it before the slope. Walking and moving punch check for sliding first on this road. Crouch slide forces butt slide with the slide flag set. A held-object drop and a bouncing box have separate stomach-slide entries outside the unladen climb.
* **Starting a slide kick off the slope.** In crouch slide with the slide flag clear, B at forward speed ≥10 can start a slide kick. Its airborne phase skips ledge checks. After the bounce, the grounded slide kick can enter freefall on a drop. But a wall hit gives backward ground knockback instead of the usual slippery-wall reflection, and the action can stop once its animation ends and signed speed is below +1. It cannot simply substitute for the recorded climb through repeated reflections.
* **Stopping over a lower floor.** Check this separately if the geometry poll can put Mario over a nonslope more than 100 below him. At slide speed under 4 after steering, `update_sliding` can zero the velocity and dispatch a slide stop in the same update. The butt and stomach stop handlers can then act on `INPUT_OFF_FLOOR` without a fresh A press. This loses stored speed and requires a successful off-floor poll, already restricted by the [support checks](ledge-flight.md). Merely setting the bit during a continuing slide does not start freefall.
* **Already airborne.** In `mario_actions_airborne.c`, airborne butt slide skips the ledge test. Its timer can change it to freefall after 30 updates only with a floor gap over 500. A wall hit can also put Mario in backward air knockback. Ordinary freefall checks for a ledge, but a fresh B or Z can replace it with a dive or ground pound before that check. Freefall recomputes horizontal motion from facing, forward speed and stick. Carrying the reflected ground velocity unchanged would predict the wrong hand position.

The useful search is now for a way to produce that height gap before the grip, including a poll that changes the support. A new slide selector alone cannot supply it. The measured climbs and the unrestricted height question remain unchanged.

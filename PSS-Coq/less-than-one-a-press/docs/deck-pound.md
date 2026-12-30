# Can Mario get 60 units of height and use Z at the box?

**Yes on the recorded flight from a supplied rebound. The 8.097-unit controller pass still has no demonstrated conversion.** Mario needs the height before he presses Z. A jump kick can reach the exact lower threshold, but a Z press during the kick does not start a ground pound.

## Two points to compare

| Last player update before a proposed Z press | Feet Y | Height over platform | Action | Result |
| --- | ---: | ---: | --- | --- |
| [3977 from the normal window warp](../instrumentation/fast-reset/near-pound.md) | −4484 | 0 | Grounded butt slide | Inside horizontally, 60 short. Both A histories reach this pass. |
| [65 after the supplied 1601 rebound and 1541 launch](../instrumentation/fast-reset/spent1541_jp.md) | −4417.564453125 | 66.435546875 | Freefall | Z on 66, box starts breaking on 70, Mario collects its star on 182. |

[BBMaths’s pickup region](box-star.md) assumes the intact box, the stationary ground-pound startup from below and the recorded order of the object updates. The lower limit is −4424. Mario needs to reach −4370 within the first three rises, which give him 20 + 18 + 16 = 54. A different way of breaking the box or a later pickup has its own requirements.

[DeckPound.v](../proofs/DeckPound.v) checks both points. At the reported X and Z on 3977, changing just the hypothetical height to −4424 puts the point inside the pickup region. Freefall would allow the attack. This comparison says nothing about generating the extra height or changing the action with inputs. The second point uses the exact recorded coordinates. Mario enters freefall eight movements before he reaches it. That distinction matters because the timer exit is unavailable at the box itself.

## What the game will do with the buttons

* In `mario_actions_moving.c`, `act_butt_slide` sends Mario to `common_slide_action_with_jump`. Its jump check runs at timer 5. It reads `INPUT_A_PRESSED` (2). Inheriting A gives `INPUT_A_DOWN` (128) without that new press. The local execution proof follows the open timer branch past the jump for every processed input lacking the A edge, including fresh Z. Leaving the ground through the normal slide step selects airborne butt slide.
* In `mario_actions_airborne.c`, `act_freefall` checks B pressed first. Fresh Z without fresh B selects ground pound. Both together select dive. The CompCert execution proof reads the actual input field and reaches the corresponding action-setting call in the JP and US functions. It starts inside the handler, after common cancels, and stops before the call executes. It assumes the input layout and load. Z has to be newly pressed.
* `act_butt_slide_air` and `act_slide_kick` can switch to freefall when the incremented timer exceeds 30 **and** the gap to the selected floor exceeds 500. [DeckFloor.v](../proofs/DeckFloor.v) checks the whole horizontal region allowed by the rounded distance test. The static mesh supplies a platform face at every such query. Any available static floor of equal or higher priority has height within 1/8 of −4484. At −4424 ≤ Y < −4370 the gap is below 114.125. The binary32 comparison against 500 is false. This assumes the poll uses such a floor, with normal list installation and selection. A stale height, different lookup or intervention needs its own argument.
* The successful flight has **500.796387** clearance above floor 778 on update 56. It converts on 57, while the gap is still available. This is a reason to aim for freefall before crossing the platform.

## Could an ordinary action on the platform supply both?

These are full movements from Y −4484 under the stated gravity and contact hypotheses. The height window is 60 inclusive to 114 exclusive. An entry in the window alone does not give the player a ground pound.

| Action or launch | In the height window | What fails |
| --- | --- | --- |
| Jump kick or grounded speed dive, initial upward velocity +20 | Movements 5 and 6, exactly +60 | Neither handler has a direct ground-pound or freefall transition. The grounded dive branch needs B, forward speed at least 29 and stick magnitude over 48 in an eligible action. |
| Forward or backward rollout, +30 | Movements 3–5 and 11–13, peak +128 between them | Neither handler has a direct transition to either action. The general-fall animation can play while the action is still rollout. |
| Slide kick, +12 | Never. Maximum +42, including the allowed single rebound. | At least 18 short even if Z were granted. The bound allows a landing up to 79 above the previous height, capped at deck level, rounds rebound speed up and discards subsequent downward motion. |
| Ordinary fresh airborne butt slide, zero upward speed | Never under the [local one-rebound bounds](near-finish.md). Maximum +32. | At least 28 short. |
| Freefall with a stored +26 from a punch off the edge | Movements 3–11. Movement 3 gains 66. | Height and Z work together. The ordinary drop needs more than 201 units of return on one axis. The fixed-facing steering bound permits less than 201 in the available time. |

The punch case grants the stored velocity. It uses the [existing steering and terrain hypotheses](../proofs/NearFinish.v), including at most 10 units of initial help on the return axis. An intervening correction, turn or unusually fast inward release is outside this exclusion. A stationary first punch with A held can select jump kick instead.

The action inventory checks generated assignments, direct calls to the two action setters and air-step flags. The two input decisions above have separate local execution proofs. The height windows use the ordinary vertical recurrences in [NearFinish.v](../proofs/NearFinish.v) and `apply_gravity` in `mario_step.c`. The inventory alone cannot exclude arbitrary helper effects, object interactions or longer combinations of actions. The successful ending is prior JP replay evidence, with the first rebound supplied. Reaching that state or another qualifying flight from normal entry remains open.

## Recheck

The selected audit passed under Coq 8.16.1 and CompCert 3.15. All 166 proof modules were in the main theorem’s import closure. The main theorem and DeckPound used six allowed foundations each. DeckFloor used four.

Run from the PSS proof directory in the Ubuntu proof environment.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.DeckPound deck_pound_checked PSS.Proofs.DeckFloor deck_floor_checked
```

# Does a higher climb make the rollout higher?

**Only the height at takeoff counts toward the top of an ordinary rollout arc.** Mario can repeat the backward rollout after either controller climb. The original breaks the box. The returns from the same deck miss the exposed star by 31 vertical units. The local film `PSS-West-Three-Rollouts.mp4` cuts from the broken box to the end of the west climb. The input log is continuous from the PSS window. All 7,567 samples from 34 through 7600 match the JP emulator on X, Y, Z, signed speed, facing and action.

## What makes Mario roll backward?

In the original [first visit](two-visits.md), B starts an uphill dive at 4076. He slides to a stop on the slope, then comes down backward. His signed forward speed changes from +0.879 at 4129 to −0.211 at 4130. His vertical velocity is zero at both samples. The reversal leaves him facing uphill while travelling toward the finish room.

In `act_dive_slide` a fresh B with `INPUT_ABOVE_SLIDE` clear selects a forward rollout for positive forward speed and a backward rollout for zero or negative forward speed. A fresh A could also request it but is outside our input budget. The stomach slide has a similar check once its timer reaches five, with zero going forward. The butt slide lacks this B exit. This distinction is why the east return needs another dive. See `src/game/mario_actions_moving.c` in the local decompilation.

Both handlers in `mario_actions_airborne.c` set vertical velocity to +30. In an uninterrupted arc the positive displacements are 30, 26, 22, 18, 14, 10, 6 and 2. **The sum is 128.** Downhill speed can change where Mario is when he reaches the top. It supplies no extra lift here.

## Three rollouts in one continuous JP controller replay

[West controller replay](../instrumentation/fast-reset/west_rollouts.py) uses Kieran’s opening, the established box break and the west climb with A held. All heights in the table use the room floor at Y −4587 as zero. B is pressed on the first airborne update. The speed is from the preceding grounded update.

| Event | Press B | Speed | Takeoff | At contact or apex | Distance from center |
| --- | ---: | ---: | ---: | --- | ---: |
| Backward into the intact box | 4238 | −14.046 | +103 | +223 on 4243, rising | 19.470 |
| Forward toward the exposed star | 7254 | +17.775 | +103 | +231 on 7261 | 3.080 |
| Backward toward the exposed star | 7533 | −22.380 | +103 | +231 on 7540 | 1.775 |

The intact box can be hit from below at +217 with the right attack and upward motion. It interrupts the first arc. The box changes action on 4245. The waiting star requires +262 at the bottom of the normal direct-contact band. Even with perfect horizontal timing, an ordinary rollout would need to start at **+134 (Y −4453)** or higher. The deck gives +103. A higher support still has to allow a rollout and leave Mario in range. The [existing local launch proof](two-visits.md#can-the-rollout-turn-into-a-ground-pound) restricts those supports.

There is a useful comparison inside this one run. The dive before the box break turned around at +103.143. The second dive started on 7374 and turned around near +135.559 on 7433–7434. That is **32.416 units higher**. He descended to the room and then climbed the same stairs. Both backward rollouts began at exactly +103. The second dive had already lost its height advantage.

The west record at +680.066 is 577.066 above the rollout launch. The east record at +646.004 is 543.004 above it. The [east controller return](two-visits.md#returning-from-the-wall-climb) begins its backward rollout at the same +103 with speed −17.342 on the preceding update. On 7100 Mario peaks at +231 only 0.484 horizontally from the waiting star. These controller runs establish access to another rollout. The climb maximum and the overall pickup question are open.

## What else works after the four +799 starts?

The following are separate [prepared trials](climb-thresholds.md#four-prepared-returns-from-799). They start with the same two points, peak and climbing motion on each wall. The only intervention is the previous one-time change of position, support and cached floor height. Each input sequence keeps A held or releases it once. No trial picks up the star.

The [calculator](../instrumentation/fast-reset/return_799_moves.py) runs seven alternatives per start. Each distance is measured at the highest point of the named action, using the closest such sample on a tie. The horizontal test needs less than 117. The feet must also reach +262 through +472 with the normal hitbox.

| Action | Feet above room | West peak | West climbing | East peak | East climbing |
| --- | ---: | ---: | ---: | ---: | ---: |
| Jump kick at the star | 163 | 12.097 | 7.206 | 5.552 | 5.825 |
| Slide kick | 145 | 6.073 | 3.676 | 2.936 | 1.580 |
| Running dive | 163 | 5.604 | 5.608 | 2.569 | 0.298 |
| Far edge, freefall and Z | 213 | 322.894 | 320.797 | 324.329 | 323.355 |
| Top step, keep A held and tap B | 163 | 463.632 | 459.620 | 462.761 | 462.217 |
| Stair punch, freefall and late dive | 151 | 477.188 | 475.253 | 482.167 | 481.643 |
| Stair punch, freefall and Z | 279 | 467.420 | 465.466 | 473.372 | 472.847 |

**The stair punch gets enough height.** Approach the corner backward and press B as the upper step interrupts the roll. A landing stop preserves +26 vertical velocity. Center the stick for one update, releasing A and B, then tap B. The punch carries Mario off the corner. With A still held, the same second B instead gives a jump kick. The rising freefall on the punch route gives Mario eleven movements to steer before Z in these examples. He reaches +169, then the pound adds 110. The nearest example starts the pound 348.466 units outside the radius. In the late dive comparison Mario is falling when B replaces Z, so he immediately loses height.

### How broad were the checks?

* [Road inputs](../instrumentation/fast-reset/return_799_road.py) tested 486 three-part stick plans from each start. By update 180, 1,605 had reached a flat floor and 339 were still sliding. None reached a listed rail, changed slide action or launched before a flat. Separately, all 7,136 one-poll combinations on the four original descents left the same slide action. Those trials varied A, B, Z and C-up with each recorded stick. No airborne butt slide was reached for a timer reset.
* [Action changes](../instrumentation/fast-reset/return_799_inputs.py) tested 25 raw stick pairs and 16 button choices one update at a time. All 43,600 inputs near the star left Mario in the respective rollout, jump kick, slide kick or dive. The script states the position and height filters. For the interrupted rollout it also tested the two following inputs separately, respecting the A release. In freefall it tried 256 fixed direction requests per start and pressed Z at every qualifying timing. All 9,216 tested pound starts with enough height were too far away. This is a finite search. The [earlier punch bound](return-freefall.md) covers variable steering under its listed assumptions.
* [JP geometry](../instrumentation/fast-reset/return_799_drop.py) clips static triangles using exact fractions. For nonrail projected origins in Y −3938 through −3785 and live destinations with at most 350 added Z per corrected quarter-step, the drop is at most 99.304 including a unit of error at either end. It takes more than 100 to leave the ground that way. From the 24 listed road triangles, a step changing each integer query coordinate by at most 82 needs over 78.25 units of rise to reach any of the 13 tested rail surfaces, even after the stated three-unit allowance. The floor query admits only 78. Different supports, larger corrections and paths over missing floors remain separate questions.

### Reproduce and watch

Use the verified controller export and static mesh described in [the climb report](climb-thresholds.md#reproduce). Run the following in the PSS project with the existing JP calculator environment.

```sh
python3 -B instrumentation/fast-reset/west_rollouts.py
python3 -B instrumentation/fast-reset/return_799_drop.py
python3 -B instrumentation/fast-reset/return_799_road.py
python3 -B instrumentation/fast-reset/return_799_moves.py
python3 -B instrumentation/fast-reset/return_799_inputs.py
```

The local workspace directory `build/pss-tyler/height799/moves/` contains the recordings and raw controller tables. `continuous-pads.csv` starts at the same sample 34 as the window replay. It requires no +799 change. The eight chapters of `PSS-799-Movement.mp4` show representative JP emulator examples of the seven alternatives, with both walls shown for the stair punch. The camera may crop the star, so the panel shows the measured distance and height at each action’s apex. All eight captures match the calculator on position, speed, facing and action from sample 34 through the last displayed sample. The other cases in the table are calculator results. No new Rocq theorem is claimed here.

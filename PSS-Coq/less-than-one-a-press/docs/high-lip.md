# A higher airborne butt slide for nim’s T11

**The best high, steerable departure in these tests was +273.629425 from floor 1220.** There is also a real freefall above +306 at the right height. It points away from the target and Mario cannot turn his facing there. Neither gave a controller-only pickup. This is a finite search plus two conditional bounds.

The comparison uses Kieran’s opening, a prepared castle approach and the normal window warp into PSS. The JP replays use the controller only after that start. They keep A down from before the warp or leave it up throughout. They never supply an in-level heading, speed or action. Counts below are per A history unless otherwise indicated. The ground and fall calculations are separate from those replays.

## What the controller can do

| Starting point | Result | What happens next |
| --- | --- | --- |
| [Rear jump kick](../instrumentation/fast-reset/chuteLip.md) with inherited A | −359.374 butt slide on 1659 | The stored slide vector has magnitude 100. Mario stays grounded and falls to −97.163 with left stick. |
| [Late braking and B](../instrumentation/fast-reset/chuteLip.md) | −316.773 on 1416 | Wall 1128 reduces horizontal velocity magnitude to 90. |
| [Upper arch](../instrumentation/fast-reset/archLip.md) | +273.629425 airborne butt slide at Y −1828.662 | Two turns of +512 leave +270.931702. A new launch six polls earlier gives +273.619049. Four polls later than the original gives +273.629211. |
| [After 1193 and 1188](../instrumentation/fast-reset/highLip.py) | +304.383942 off 1541 at 3686 | At 3698 Mario is above +306 but still in ordinary freefall. |
| [Lower landings](../instrumentation/fast-reset/highLipLand.md) | 470 airborne slide entries in 1,840 follow-ups | Fastest +230.528. Even the highest is at Y −3757.317. The prior [six-turn example](../instrumentation/fast-reset/land-drop1191.md) on 984 remains too low. |

The **306** figure is a search benchmark. The [255 prepared even-yaw pickups](../instrumentation/even-1189/README.md) require a specific ground arrival at −314.211304 facing −7554 before 1189, with A inherited for those successful continuations. Their starting Y coordinates range from −2268.684 to −2248.695. XZ gaps use the nearest of the 255 points. They ignore height, heading, signed speed and action, which must be checked separately.

### Getting above 306 in the wrong action

The 1541 example uses the row beginning `3 2 31112 3686` in [the archived inputs](../instrumentation/fast-reset/highLip.pads). Give full forward stick relative to Mario and the changing camera. Both A histories give the following JP trace.

| Poll | X | Y | Z | Speed | Facing | Horizontal gap |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3686 | 1446.385 | −1942.306 | −2714.168 | +304.384 | −4196 | 2878.32 |
| 3697 | 128.005 | −2162.306 | 374.338 | +306.034 | −4196 | 6157.20 |
| 3698 | 7.789 | −2206.306 | 655.934 | +306.184 | −4196 | 6460.21 |

At 3698 the horizontal displacement was 306.184. The speed is real. The target is back toward negative Z. A stick can change sideways motion in freefall without changing the facing. The needed steering action has to start earlier.

## How far did the search go?

The [ground calculator](../instrumentation/fast-reset/turn-drop1191.cpp) followed 15,254,833 rows from six archived floor 982 banks. Some rows use a projected last walk from a controller prefix. We stopped at the first drop, unsupported step, sample 3750 or a starting speed magnitude below 255. Of 5,042,046 projected drops, 3,791,864 met Y ≥ −3400 and absolute speed ≥ 270, covering 28 last supporting triangles. Counts include repeats across banks. The highest of the 9,304 drops at ≥ 306 was at Y −2692.000, already 423.315 units or more below the lowest even-yaw start.

| Last support before a drop with speed magnitude ≥ 306 | Projected rows | Fastest signed speed |
| --- | ---: | ---: |
| 1455 | 4,429 including one negative | +318.883850 |
| 1481 | 4,331 | +311.748230 |
| 1483 | 544 | +307.883850 |

The [fall model](../instrumentation/fast-reset/land-drop1191.cpp) deduplicated position, speed, facing and floor. It tried center and four cardinal directions relative to Mario for the first three updates, then chose again for the rest, skipping redundant choices on short falls. It stops on a landing, a modeled knockback, a map exit, a height cutoff or 49 updates. It omits grabs, ceilings and action changes.

* At speed magnitude ≥ 298, 414,686 distinct starts gave 10,367,150 trials and **zero modeled landings**.
* At ≥ 270, 1,811,006 distinct starts gave 45,251,826 trials. There were 2,262 landings from 420 distinct starts. The highest was at Y −1223.202. This larger set includes the faster set.
* [JP controller test](../instrumentation/fast-reset/highLip.py) of the fastest case per floor and sign at ≥ 298 reproduced all nine drop states to 0.001. From each we tried the 30 movement alternatives starting three polls before the drop through two polls after, observing up to 45 updates per branch. All 1,080 trials starting by the drop kept the same position, speed, facing, action and floor on that poll. Across 1,620 branches there were 45 ground-pound landings. The 18 late airborne slides on these branches had speed magnitude below 36. No box or pickup event occurred.

The [separate 291,373-row check](../instrumentation/fast-reset/highLipLand.md) also tested 122 nearby drops and 18 fast starts. Its counts overlap this search. On all 2,147 fast cases starting their last update on 1456, the final supported quarter-step was on 1455.

## Why 1240 nearly worked

The [upper-road replay](../instrumentation/fast-reset/highRoad.py) took every retained landing record above Y −2250. All 63 cases reproduced in JP, including repeated starting poses with different air controls. Mario landed on 1247 in 18, on 1231 in 44 and on 1230 in one. The 30 movement alternatives gave 1,890 continuations. None set the slippery-floor input on the first landing update. In 1,740 Mario went straight into freefall. The remaining 150 stayed in the landing action on 1240. These came from five runs over 1231.

For example, on tune row 691 with stick ID 35407, three airborne sticks (−121, 0) put Mario on 1231 at +268.041 facing −774. Center takes him onto 1240 at +267.641. **The slide flag now appears, but the game selects a stomach slide.** From the five centered cases we tried 128 full-stick directions apiece. In all 640 trials JP recorded stomach slide as the previous action when Mario entered ordinary freefall. There was no airborne butt slide in four updates.

The order in the decomp explains why. In `mario_actions_moving.c`, `common_landing_cancels` checks for a slide. In `mario.c`, `ACT_BEGIN_SLIDING` chooses butt slide only if Mario faces strictly within a quarter turn of the downhill direction. This test uses facing regardless of the speed sign. Stomach slide sends Mario to ordinary freefall at an edge. The choice happens before slide steering.

We therefore tried [approaching backward](../instrumentation/fast-reset/backLip.py). All 129 negative drops above Y −1700 in the retained rows came from 1230 and reproduced in JP. Each of the first two air polls used center or one of eight relative directions independently. Of 10,449 sequences, 36 landed on 1230 and none reached 1240 on the centered follow-up. Another 128 directions from each of the 36 landings gave 4,608 immediate freefalls and zero airborne slides over the next four polls.

## Can the stick alone supply the turn?

[Rocq](../proofs/AirLip.v) checks the timer and height guard in JP and US Clight and bounds two hypothetical uninterrupted airborne butt slides. The direction and speed goals come from separate prepared finishes. No proof says the controller starts the action there.

* For the [even arrival](../instrumentation/fast-reset/compareEven.md), turning from −24158 to −7554 and ending at −314.2113 or more negative takes at least **33** steering updates and starting speed magnitude **372.26** or greater. With a fresh timer the gap above the floor must stay at most 500 on updates 31 through 33. The controller already has exactly −314.211304 at the close approach. That leaves no budget for this backward turn.
* On the positive branch, turning from −9467 to −20470 for the [1041 approach](t11-routes.md) and retaining at least +317.2113 within 30 steering updates needs at least **22** updates and **+325.39** initially.

The per-update model assumes the specified no-wind speed law, facing within 1.01 yaw units of the sine-based change, normalized magnitude in [0,1] and the relevant high-speed interval throughout (−1000 to −36 or +36 to +512). The guard argument assumes a fresh, nonwrapping timer. A wall turn, another action, a speed gain outside these assumptions or a different finish needs a new calculation. The PSS pipeline passed the full integration and selected assumptions checks for `pss_speed_boundary` and `air_lip_checked` with 84 modules. These are conditional bounds, not a global minimum.

**Next priority.** Keep the even line’s speed and use a collision for most of the turn. Change the approach to 758 enough for a different position or yaw to survive sample 3614, then measure the turn at 1194. For an airborne retry, test entering the sloped part of the road already facing downhill. A neutral landing on a flat triangle one poll earlier can cost the entire opportunity.

## Reproduction

From the workspace root use the JP Wafel interpreter with the scripts under `PSS-Coq/less-than-one-a-press/instrumentation/fast-reset` and the local movie `build/pss-tyler/into1044/fast44.m64`. The tracked pad tables contain only the selected controller suffixes and comparison metadata. Run `highLip.py MOVIE`, `highLip.py MOVIE --forward` and `highRoad.py MOVIE`. The other three JP studies have their own commands in the linked reports.

To reconstruct the large survey, compile `turn-drop1191.cpp` and `land-drop1191.cpp` with the existing JP tables and six input banks as in [the earlier return](../instrumentation/fast-reset/turn-drop1191.md). Use Ubuntu-24.04, C++17, `-O3 -ffp-contract=off -fopenmp` and the decomp include directory. Keep generated data under `build/pss-tyler/high-lip`. From the adjacent `corner-study` directory run the ground program with `--high-lip` into `../high-lip/drops`. From the workspace root `highLip.py --select` generates the fast subset and its pad table. Run the landing program with argument 4 from `corner-study` on each of `fast` and `drops`. Save the latter output as `../high-lip/all-landings`. Finally `highRoad.py MOVIE --extract` reconstructs the short fall cases. `backLip.py MOVIE` uses the full drops file and the tune paths. Parallel order can change the representative of an identical projected pose.

# Landing flat before the chute

**The delayed second C-up tap works.** After a kick from a backward walk, Mario can land on 1790, steer one more walking step on flat 1783, then enter 778 in first-person deceleration with the selected yaw and over 354 backward speed. This avoids both the [immediate slide on landing](aim-kick.md) and the wall reset. No tested continuation here completes the route to nim’s T11 and Kieran’s reference finish.

## One controller example

The [JP replay](lip-timing.py) uses the ordinary window warp after the prepared castle approach, the existing floor 982 charge and [fast44](../air-1044/starts.py) through 3606. Keep A held from before the warp. The script gives all raw pads for 3607–3634. Sample numbers denote completed updates.

| Sample | Control | Action and floor | Speed | Facing |
| ---: | --- | --- | ---: | ---: |
| 3623 | End the 17 walking sticks | Walk on 1790 | −366.183868 | −1098 |
| 3624 | B + C-up with (60, 95) | Jump kick | −365.333557 | −1098 |
| 3634 | End the 11 kick sticks | Freefall landing on 1790 | −356.818359 | −1098 |
| 3635–3637 | Center three times | Landing on 1790 | −356.818359 | −1098 |
| 3638 | C-up with (13, −21) | Walk on 1783 | −355.718353 | −626 |
| 3639 | (0, −120) | Decelerate on 778 | −354.718353 | −626 |
| 3662 | Center from 3640 | Turn on 1136 | +331.718353 | +16140 |
| 3679 | Center | Turn on 1007 after 1008 pushes | −314.718353 | +8842 |
| 3682 | Center | Turn on 1204 | +311.718353 | +19162 |

Landing occurs at X −7077.794922, Z 4168. The three centered updates carry Mario to X −6963.197266 along the wall. The aimed walking step ends at X −6873.229004, Z 4147.393555 with action state and argument zero. Both flat positions have Y −4587. The deceleration step crosses onto the slope at X −6802.760742, Z 3794.548.

## Why one sample matters

The [moving landing code](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1723-L1812) checks for sliding first. On this flat floor, with negative speed and zero analog magnitude, the first three updates keep horizontal motion without the 0.98 landing friction. The fourth reaches the timer limit. The [landing stop](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_stationary.c#L839-L903) allows a [nonzero stick to enter walking](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1117-L1134). C-up at 3638 sets the camera request, but the first-person input bit is still clear that update. At 3639 the bit is set and Mario begins decelerating before he crosses onto the slope.

* Tap C-up on 3634, 3635, 3636 or 3637 instead. Mario stops in first person by 3638.
* Tap on 3639 or omit the second tap. A second walk reaches 778 and Mario enters butt slide at 3640. His speed is −97.099 by 3641.
* Keep the 3638 tap but remove C-up from the initial B press. Mario still kicks, landing 0.445 units farther east. The same 3638 stick now gives yaw −688 and reaches 778 immediately. Slide wins on 3639. Removing B instead yields stationary first person by 3637.
* With A up throughout the same pads give a moving punch at −358.184 on 3624. Speed falls to −246.184 on 3638 and zero on 3640.

## How many sticks work?

Hold the rest of this example fixed. Sweep all 65,536 signed-byte stick pairs on 3638 with C-up. Compare the next completed update with (0, −120).

| Walking result at 3638 | Next outcome | Pairs |
| --- | --- | ---: |
| Already on 778 | Butt slide | 33,220 |
| Sidestep on 1790 | Reset to −32768 | 31,786 |
| Sidestep on 1785 | Reset to −24576 | 110 |
| Neutral | First person at rest | 225 |
| On 1783 without sidestep | Deceleration on 778 with yaw retained | **195** |

The 195 pairs give 27 distinct facings ranging from −651 through −435 with gaps. The smaller default test tries 464 distinct predicted nonzero walking angles. It also finds all 27. Follow one example per retained facing until deceleration ends, magnitude falls below 230 or sample 3795. All turn on 1136. Twenty-one turn on 1194, including 18 that subsequently turn on 1186. None touches 1038 or 1189 in that interval.

Changing **only** the 3638 stick to (17, −29) gives yaw −526. Mario turns on 1136 → 1008 → 1199 → 1194 → 1186 → 1048 → 890. At 1194 on 3692 he has −301.718 and yaw −24684. At 890 he has +283.718 and yaw −7554, then goes airborne by 3715. This reaches a familiar facing at the wrong speed, sign and location.

These are finite JP comparisons outside Rocq. Other launch positions, input sequences, later air controls and A-up routes remain open. From the workspace with the [guide variables](../../docs/guide.md) run

```powershell
& $python -B "$pss/instrumentation/fast-reset/lip-timing.py" $movie
& $python -B "$pss/instrumentation/fast-reset/lip-timing.py" $movie --sweep
```

# Walking again after clearing C-up with a jump kick

**With inherited A, Mario can clear the camera request at −382.082 and recover walking at −373.331.** A second route reaches the west wall on 778 with both bits off and a choice of headings at −355.717. The first needs a second C-up tap to follow the tested return. The second loses speed on the slide. Neither gives the T11 pickup.

The [JP checks](other-actions.py) use controller input only in PSS after the usual prepared castle approach, window entry and [982 charge](../east-charge/README.md). They run both routes with A inherited and A up throughout. No new A press occurs. The [fast44 template](../air-1044/starts.py) starts at 3585. nim identified T11 and Kieran developed the reference movies.

## Rear wall

### Matched inherited-A comparison

The [two input streams](kick-comparison.py) differ **only in the B press at 3608**. A is held in both before entering PSS. Both use the same raw stick and C-up taps. At 3607 both have −383.783966. A negative value means backward movement relative to Mario's facing.

| Sample | Add B to C-up | C-up alone |
| --- | --- | --- |
| 3608 | Jump kick −382.933014 | Walking −382.683960 |
| 3609 | Request clears at −382.082367 | Request stays on, decelerating at −381.683960 |
| 3614 | In the air | −376.683960 |
| 3615 | In the air | Stops at Z = 4168 |
| 3616 | In the air | Stationary first person |
| 3618–3621 | Landing at −374.431061 | Zero |
| 3622 | Walking at −373.331055 | Zero |

The kick lets Mario stay near the rear wall and delay his departure. The alternate line moves out earlier at X = −5741.882, reaches the wall beside the chute opening and stops. This comparison holds the later inputs fixed. A different no-kick setup can retain speed, including the [ordinary fast departure](README.md).

**What does C-up add?** With A already held, pressing B alone at 3608 also starts a jump kick. The [moving punch check](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L840-L849) reads A down. When B and C-up are pressed together, the kick disallows first person and the new request clears on the next poll. Omitting the first C-up tap means the request stays off. Keeping the second tap at 3622, the B-only comparison lands at −374.431000, X = −5770.911133, about 0.293 farther east than with both buttons. Omitting both B and the first C-up tap gives freefall at −7.185 on 3618. These last two branches are JP replay checks outside the video.

The [airborne kick](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c) uses `update_air_without_turn`. In the paired example Mario's signed speed loses about 0.85 in magnitude per update through landing. The rear wall limits displacement while the speed value stays large. A centered stick on the three landing updates keeps −374.431061 unchanged. The speed display reports `forwardVel`, so a large negative number can coincide with very little visible displacement.

The two local gameplay captures use the JP ROM and the level selector with A already held. A separate JP Wafel replay starts at the castle warp. For each branch the captured game's action, signed speed, position, floor height and facing match that replay on every sample from 34 through 3711. The first visible difference occurs at 3608. The real-time comparison has audio from the kick side. The silent replay shows each game frame eight times. Both show signed forward speed, recorded inputs and the C-up request from the synchronized replay.

### Attack with A held or released

Use fast44 through 3606, then (8, −56) on 3607. On 3608 press B and C-up together with (0, 127). Keep that stick through 3618 with no additional buttons. Center on 3619–3621, then tap C-up at (0, 127) on 3622, use (0, −120) on 3623 and center.

| Sample | Inherited A | A up |
| --- | --- | --- |
| 3608 | Jump kick −382.933014, request on | Moving punch −375.783966, request on |
| 3609 | Both bits off, −382.082367 | Both off, −367.783966 |
| 3618 | Lands on 1795 at −374.431061 | Punch −295.783966 |
| 3621 | Still −374.431061, X −5757.007 | Punch −271.783966 |
| 3622 | Walking at −373.331055, request back on | Punch −263.783966 |

On the flat, [moving punch](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L840-L861) checks A down and can initiate a jump kick. A up keeps the grounded punch and costs eight speed per update here. Both actions disallow first person. This clears a request set on the attack update, before deceleration locks out the attack choice. In the [landing code](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L1722-L1733) centering with negative speed avoids the analog friction path. Three neutral landing updates retain the kick's horizontal speed.

The inherited route uses the standard rear sidestep after the second tap. It reaches 782 at −366.331055 with yaw zero on 3629. Both bits are back on. The turns through 3690 are 1135 → 1008 → 1199 → 1194 → 1188. At 3679 the speed is **+316.331055**, above the [prepared speed](../bypass-1192/late-aim.md#the-target-after-1191), but Mario is at X = 101.093, Z = −6512.745, yaw +21564. Neither 903 → 1034 nor 903 → 1038 appears through 3690.

## West edge with the request off

Use fast44 through 3622. On 3623 use (−52, −128), then play the 11 sticks in `WEST` from 3624 through 3634, tapping B and C-up together only on 3624. Center on 3635–3637. With inherited A the request clears at −364.481476 on 3625. Mario lands at −356.816589 and keeps that speed on the three neutral updates. Both camera bits stay off through the following comparison. Use (0, −120) on 3639 and center on 3640.

| Stick on 3638 | Walking X, Z on 778 | Walking speed | Facing | Butt slide on 3639 | Neutral on 3640 |
| --- | --- | ---: | ---: | ---: | ---: |
| (0, 127) | −6819, 3795.088 | −355.716583 | +901 | −353.606964 | −97.069099 |
| (−127, 0) | −6738.794, 3810.334 | −355.716583 | −3195 | −354.625916 | −97.114998 |

A up gives a grounded punch at −350.183868 with both bits off on 3625 and −246.183868 on 3638. The two sticks then give identical motion.

The inherited-A screen used 426 facing representatives at 3623, 11 kick sticks aimed opposite Mario's facing relative to camera yaw and three centered landing updates. From landings still south of the chute (Z > 4067) with speed below −355, hold each cardinal stick for up to six walking updates. Count the first entrance at −6869 ≤ X ≤ −5845 and Z ≤ 4067. For each of **523 entries** try all eight combinations of B, Z and C-up with (0, −120), then center. All 4,184 trials gave butt slide on both updates. The largest final speed magnitude was **97.479813**. The [walking slide test](flags.md#one-update-of-steering) comes before attack, braking and crouching. Different entry geometry or a change before the slippery floor remains open. These are finite replays.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace root with the local JP runtime.

```powershell
& $python -B "$pss/instrumentation/fast-reset/other-actions.py" 'build/pss-tyler/into1044/fast44.m64' --scan
& $python -B "$pss/instrumentation/fast-reset/kick-comparison.py" $movie build/pss-tyler/kick-film
```

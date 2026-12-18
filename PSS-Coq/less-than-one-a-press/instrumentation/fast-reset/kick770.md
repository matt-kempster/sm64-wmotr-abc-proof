# Can a jump kick or braking carry −5720 through 770?

**Walking with C-up reaches the exact reflection yaw on 770, 13 updates later and 14.900116 speed short of [row 48](link1198.md).** The jump kick preserves −5720 until landing. Braking reaches 770 at a similar angle and stops. The requested state on 3618 remains open.

The [JP controller replay](kick770.py) uses Kieran’s opening, the prepared castle approach, the ordinary window warp and the floor 982 charge. All cases follow row 48 through 3606. No in-level state changes or new A presses are used. The samples count completed updates.

## What happens by 3618?

On 3607 keep the row 48 stick (−123, −126). With inherited A, B + C-up starts a jump kick at −380.083069. Use (0, −120) and center. By 3618 Mario has landed facing −32768 at Z 6475 with −355.083038. With A up he is still punching against the same wall at −287.493744. Z + C-up instead gives a stationary crouch on 3607 under both histories. Neither alternative makes the chute in time.

## A later controlled reflection

Use the `LATE` sticks in the replay with C-right on 3611, then C-up with (−102, −103) on the final walk, 3626. Use (0, −120) on 3627 and center. The following turns match across A histories.

| Sample | Event | X | Z | Speed | Facing |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3626 | Walk | −6884.950 | 4230.746 | −361.493622 | −5720 |
| 3631 | Before 770 | −5952.881 | 2707.648 | −356.493622 | −5720 |
| 3632 | 770 | −5895 | 2405.771 | +355.493622 | −27048 |
| 3638 | 779 | −6819 | 610.662 | −349.493622 | −5720 |
| 3644 | 770 | −5895 | −1152.197 | +343.493622 | −27048 |
| 3650 | 1128 | −6774.062 | −2848.906 | −337.493622 | −11552 |

The prepared 770 exit on 3619 has X −5895, Z 2027.645, speed +370.393738 and yaw −27048. The controller exit is 378.126 units farther toward positive Z. Although the first three turning walls match, the fourth movement with a reflection pushes against both 1130 and 1128 and turns on 1128. The next turns through 3695 are 1209 → 1055 → 1007 → 1201 → 1193 → 1188.

## Changing the action near the lip

* **Kick from the earlier walk.** Use `EARLY` with C-right on 3614. On 3625 Mario faces −5720 walking at −362.593628 against 698. Press B + C-up with (68, 89), then (21, 110), (15, 111) and (12, 111) with inherited A. He lands on 782 on 3629 at −359.188507 with −5720 intact. Centering twice starts a butt slide at −351.209351 then leaves −97.225983. With A up the moving punch leads to a butt slide by 3628.
* **Kick from the later walk.** Omit C-up on 3626 and use B + C-up with (71, 87) on 3627, followed by (62, 93). Inherited A yields a landing on 778 with −5720 and −359.793488 on 3628. Two centered updates reduce that to −97.206360.
* **Brake from the earlier walk.** All 65,536 Z + C-up sticks on 3626 with inherited A give 43,332 crouches, 225 standing against the wall and 21,979 crouch slides that enter fast braking on the following centered update. Zero enter braking at −5720. In the same 16-unit sine-table bin, 556 have yaw −5723 and 429 have −5716. **All 985 reach 770 on 3632 and stop at zero speed** with centered controls. This follows the negative-speed branch of `slide_bonk` in `act_braking`. It differs from the reflection used by `act_decelerating`.
* **Press B on contact.** Use Z + C-up (−97, −126) on 3626 and center through 3631 for braking at −350.330109 and yaw −5723. With inherited A every one of the 65,536 B sticks on 3632 yields a butt slide on 770 above 310 in speed magnitude. On the next centered update all remain in butt slide with maximum speed magnitude 97.202652.

These are local tests of specific prefixes and follow-up inputs. Other timings and ways to steer toward nim’s T11 remain open.

Run with the [guide variables](../../docs/guide.md). Omit `--full` for the fixed controls alone.

```powershell
& $python -B "$pss/instrumentation/fast-reset/kick770.py" $movie --full
```

# Controller access to the gap beside 1136

**Two controller returns from floor 982 leave the road through the west gap.** The faster one enters freefall at −326.083801 on sample 3662, five updates after the last turn. Both recover input on the next poll. Neither reaches nim’s T11.

## Inputs

Start with the ordinary PSS window entry and [982 charge](../east-charge/README.md). The castle approach can be prepared. Use [fast44](../air-1044/starts.py) through sample 3609 and the first 20 [EAST sticks](../rear-walk/alternatives.py) through 3629. Use one raw stick per update below, press **C-up only on the last listed stick**, use (0, −120) without C-up on the next update and then center. A is up throughout or held from before entry. The [JP replay](west-gap.py) checks both histories. nim found T11 and Kieran made the reference recordings.

| Last turn | Sticks starting at 3630 | C-up | Speed and yaw at the chute mouth |
| --- | --- | ---: | --- |
| 783 | (60, −71), (37, −30), (49, −50), (32, −37), (59, −63) | 3634 | −353.083801, +5924 |
| 1066 | (48, −71), (24, −41), (27, −59), (29, −86), (19, −66), (11, −29), (11, −29), (8, −15), (56, −33), (50, −35), (27, −23), (53, −60) | 3641 | −345.383759, +8210 |

The key is to cross the road from the opposite wall. Both paths use first-person deceleration all the way to the departure. Wall numbers in the turn sequences are the last logged push when signed speed changes sign.

* **779 → 770 → 779 → 783.** Wall 783 sends Mario west on 3657 at −331.083801, yaw +5354. He ends 3661 on floor 1407 at X −6513.326660, Z −3576.591797. On 3662 the first two quarters get pushes from 1129 and 1136. The third quarter passes beyond the endpoint without a wall push. Its X is 2.995605 units west of the vertex.
* **779 → 770 → 779 → 770 → 779 → 770 → 1128 → 1066.** After the 1128 contact on 3671, wall 1066 sends Mario back on 3675 at −312.383759, yaw +9066. He ends 3678 at X −6446.576172, Z −3722.363037 on floor 1414. Quarter four on 3679 clears the endpoint by just **0.020508** along X.

| Freefall sample | X | Y | Z | Signed speed | X velocity | Z velocity |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3662 | −6566.995605 | −3751.896973 | −3766.493652 | −326.083801 | −159.854919 | −284.213043 |
| 3679 | −6564.020508 | −3743.549805 | −3794.700439 | −308.383759 | −235.354919 | −199.270203 |

The selected floor is the death plane 1653 at Y −8191. Mario is still in the air above it. For A up, a separate JP Mupen64Plus replay used the existing level select to start the stage and only controller inputs inside it. The action, signed speed, XYZ, floor height and facing matched Wafel on every completed sample from 35 through 3674 and 3691 respectively, comparing floats as binary32. This checks the neutral continuation. The button variations below are Wafel trials.

## What becomes controllable?

On both departures the camera request and first-person input remain set until the next poll. On that next movement, every unbuttoned raw stick clears both bits, keeps Mario in freefall, touches 943 and moves west and toward decreasing Z. These are **262,144** tests across two starting states and two A histories. The results matched across A histories.

| Last turn | First air sample | Signed speed range | Most eastward X velocity | Z velocity range |
| --- | ---: | --- | ---: | --- |
| 783 | 3663 | −325.234 to −322.234 | −149.956 | −287.238 to −277.091 |
| 1066 | 3680 | −307.534 to −304.534 | −226.999 | −205.445 to −190.058 |

With a centered stick, **B or B with Z** gives backward air knockback on 943. The apparent reversal to +308.733795 or +291.033752 lasts only one update. The next neutral movement has −16. **Z alone** starts a ground pound at zero horizontal speed. Centering thereafter lands on 1137 at 3678 or 3695. This is access to the rail with a loss of momentum. T11’s direct launch is near X +993, Y −2369, far east and more than 1,370 units higher.

## Relation to the 876 simulated departures

The [supplied-direction grid](slide-corner.md#would-an-actual-departure-keep-the-speed) used one braking position on 1416 and integer magnitudes 306–320. It found 876 departures, beginning at yaw +6656. This is a threshold on that grid only. The two new replays solve access to the **same opening** from different positions, at different speeds and headings. Neither reproduces one of the exact 876 starting combinations. At the original 3660 position, [all 65,536 sticks without B or other new buttons](east-brake.py) produced the same stop on 1414. All 65,536 with B stayed grounded in butt slide. Another 2,304 cases combining 256 masks of B, Z, L, R and C buttons with stick axes in {−120, 0, 120} stayed grounded. These counts are per A history. The revised braking prefix also fails all raw sticks with B. The [conditional corner proof](slide-corner.md#what-rocq-proves) allows the greater westward travel on these new routes.

Reproduce from the workspace with the [guide’s variables](../../docs/guide.md). Omit `--sweep` for just the two paths and centered button checks.

```powershell
& $python -B "$pss/instrumentation/fast-reset/west-gap.py" build/pss-tyler/into1044/fast44.m64 --sweep
```

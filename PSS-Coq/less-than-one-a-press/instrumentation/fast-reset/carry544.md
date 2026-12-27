# Nearly twice the speed past Rory’s rail

**Mario clears wall 894 on the road side at +118.478394 on sample 524.** The [old 544 launch](pinBypass.md) cleared it at +61.537708 on 550. That is 92.5% more speed and 26 controller polls earlier at the same checkpoint, the first airborne sample past Z −2810 over floor 1584. Both runs touch the long side at 1050. Neither needs a push from the short end at 894.

The [JP replay](carry544.py) starts from the ordinary PSS window warp with Kieran’s opening. The castle approach can be prepared. There are no in-course changes to Mario or the camera. We replayed the same sticks and extra buttons with A inherited and with A up throughout, checking for fresh A presses. **This is a controller route to and past the rail. The box star is still open.**

## Keep the speed the rollout already gives you

At the end of the rollout on 501 Mario has +104.514229 on floor 1231. We branched at that exact spot and kept the inputs after 502 the same. The sign of the stick on 502 changes what action runs.

| Stick and extra button on 502 | Action | Speed on 502 |
| --- | --- | ---: |
| (−110, 127) or (0, 127) | Walking | +48 |
| Center or C-up at center | Freefall land stop | 0 |
| (−32, 127) and Z | Crouch slide | +104.511116 |
| (0, −120) | Turning around | +104.114227 |

Walking hits the +48 cap in `update_walking_speed`. Pulling back starts a turn. Before Mario can finish it, center the stick and tap C-up. Mario is now braking at **+103.714226**, still facing −32097. Set up the direction during the dive slide. The slope builds speed while Mario brakes. With Z on 502 he still has +100.705 on 524 but is short of the end of the rail. [Other rollout lines](early544.md) include an outside crossing and a +119.040 launch which costs more speed in the turn. [Keeping the walk](fast544.md) gave +72.083 on the road side.

## Exact inputs

Use Kieran’s fast44 through 461. Keep the chosen A history throughout. Each pair gives raw X and Y. Only the extra buttons shown are pressed.

| Sample | Stick | Extra button |
| --- | --- | --- |
| 462–479 | (−18, 127) | None |
| 480–501 | (−6, 127) | B on 480 only |
| 502 | (0, −120) | None |
| 503–520 | (0, 0) | C-up on 503 only |
| 521 | (80, 127) | B |
| 522–524 | (61, 107), (62, 107), (62, 106) | None |
| 525–529 | (−88, 87), (−89, 86), (−90, 84), (−92, 82), (−94, 80) | None |
| 530–537 | (−19, 120), (−18, 120), (−17, 120), (−16, 121), (−14, 121), (−12, 121), (−9, 121), (−8, 121) | None |
| 538–545 | (0, 121) | None |
| 546 | (18, 121) | None |
| 547–558 | (0, 121) | None |

## A second takeoff

| Sample | Action and surface | Speed | Facing | X | Y | Z |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 520 | Braking on 1220 | +117.788658 | −32097 | 1456.429 | −1911.875 | −2478.893 |
| 521 | Airborne butt slide | +118.555420 | −32391 | 1455.354 | −1911.875 | −2508.366 |
| 524 | Past 894 above 1584 | +118.478394 | +32425 | 1506.860 | −1923.875 | −2864.069 |
| 530 | Bounce on 1584, vertical speed +18 | +117.189827 | −31303 | 1502.158 | −2028.968 | −3479.243 |
| 545 | Grounded butt slide on 1040 | +119.439812 | −31303 | 1294.484 | −2166.879 | −5208.447 |
| 546 | Airborne again above 1516 | +120.973221 | −31311 | 1290.336 | −2166.879 | −5238.043 |
| 549 | Flying over 1509 | +121.423225 | −31311 | 1239.714 | −2178.879 | −5598.324 |
| 556 | Landing on 1501 | +122.473236 | −31311 | 1125.127 | −2337.385 | −6413.855 |
| 558 | Two pushes from 1192 | +98.880104 | −30993 | 1079.126 | −2316.778 | −6609.490 |

From that one landing on 545 we tried **all 65,536 raw stick pairs** on 546 for each A history, with no extra buttons. Every pair started airborne butt slide. Facing ranged from −31815 to −30795, a span of 1020 yaw units, about 5.60°. These are extrema. We have not established every intermediate yaw. Speed ranged from +115.899109 to +120.973221.

Check actual travel as well as the speed field. On 546 Mario moves only 29.89 horizontal units before leaving the floor. The stored slide vector has length 100. On 547 the airborne update restores travel of about 121.12 in a single poll. On 557 Mario is grounded and the stored slide vector is back down to 100. This time the next update stays grounded, meets 1192 and loses speed. Continuing to follow his facing through 634 never triggered nim’s wall pair, the box or the star.

Changing only the sticks after 524 also lets Mario [fly within 0.060 horizontal units of the 1509 reference](air1509.md) while retaining steering. This is a different continuation from the speed comparison above.

## How wide was the search?

* For each of two rollout choices with inherited A we tested 256 B sticks on 521, then 33 relative directions per airborne launch. Of 8,448 follow-ups for the (−18, −6) choice of X sticks, 1,550 cleared 894 over 1584. The (−17, 0) choice gave 265 out of 5,247.
* From the +118.478394 crossing we tried 17 steering angles for eight durations, then followed facing. All 136 per A history bounced, 68 went over 1508 or 1509 above Y −2500, and 11 got freefall above +100. No T11 pair or box-star event appeared through 609 or the trial cutoff.
* On the fastest airborne continuation of that grid we tried the 30 standard action sequences at each sample from 525 through 559, observing up to 12 updates. None of the 1,050 trials per history recorded the pair, a ground pound, freefall at +100 or above, the box or a pickup. The exhaustive single-poll check on 546 subsequently improved the speed on this line.
* An [earlier charge at the arch](arch544.md) gives much higher speed. Its westward drift prevents a direct return under the stated flight bounds. The fastest crossing here is a measured example. There is no global speed ceiling or minimum pickup speed implied by these comparisons.

## Replay and checks

From the workspace with the [guide variables](../../docs/guide.md), use the local JP setup. `finish` plays one pad sequence all the way through without branching. Use `compare`, `after`, `relaunch` or omit the mode for the input comparison, continuation menu, full stick sweep or initial search.

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/carry544.py" build/pss-tyler/into1044/fast44.m64 finish
~~~

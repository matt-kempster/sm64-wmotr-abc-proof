# What can the eastward reflection do?

**A different controller approach reaches 1189 via 1140, 1001 and 1198 at −302.883850. The four ordinary turns cannot produce the direct T11 entry from 1510 under the heading and speed conditions below.** The earlier 997 freefall keeps more speed but sends Mario toward increasing Z. The [west gap](west-gap.md) is reachable on two other controller paths. No path here completes the box-star pickup.

nim identified the T11 spot. Kieran developed the reference recordings. These JP Wafel replays use a prepared castle approach, ordinary PSS window entry and [floor 982 release](../east-charge/README.md) on 3584. A is up throughout or held from before the warp. Saves repeat valid input prefixes. All in-stage changes here use the controller.

## Getting to 1189

Use [fast44](../air-1044/starts.py) from 3585. Change 3624 to **(−126, 44)**, keep 3625 at (−35, 47), press **C-up with (−15, −57)** on 3626, then release C-up with (−31, 53) on 3627 and center thereafter. The [replay](east-control.py) checks the sign-changing turns using the last push of each turning update. The same sequence was already known on the [earlier bypass](../early-east/README.md), at about 0.195 less speed magnitude on 1189.

| Sample | Turn | Signed speed | Facing | X velocity | Z velocity |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3627 | Chute mouth | −361.884 | −4975 | +166.17 | −321.48 |
| 3655 | 1140 | +333.884 | +11589 | +299.15 | +148.29 |
| 3666 | 1001 | −322.884 | −1197 | +37.07 | −320.75 |
| 3676 | 1198 | +312.884 | +15271 | +311.08 | +33.53 |
| 3686 | 1189 | −302.884 | +28615 | −117.62 | +279.11 |

**1001 does supply the needed change to decreasing Z.** It also sends nearly all the speed along Z for the next ten movements. By 1189 the speed is below the [direct bound](../../docs/t11-facing.md) and most of the motion is toward increasing Z. The replay leaves the road on 3698 without the 903/1034 pair.

There is a useful distance check even before 1189. On 3676 Mario has X −1061.849854 at +312.883850. The next six unit-loss movements cover at most 1856.304 along X if all speed is eastward and there is no extra travel from pushes. The seventh leaves only 305.883850. Reaching X 993 before the direct launch would need at least 2054.849854. Even granting the entire sixth movement before the launch leaves over **198.54** extra units to find. This estimate assumes a unit loss per movement and the direct launch speed threshold. It allows other trajectories to reach 1198 sooner.

## What Rocq proves

[EastTurn.v](../../proofs/EastTurn.v) feeds [pss_speed_boundary](../../proofs/MainTheorem.v). It calculates the normal angles from the generated JP and US collision and arctangent tables and checks the positive glancing interval and the reflection assignment in the generated ground code. It uses the existing speed reversal, facing component and direct ground-probe checks. These are syntax and data checks plus a conditional arithmetic theorem. They do not execute a complete collision or controller history.

1. Take a negative-speed approach with facing h in [−16384, 0]. The first regular turning contact is on 1139 or 1140, both with normal yaw +3307. Assume the nonnegative difference 3307 − h passes the ordinary turning test, outside [10922, 21845]. This excludes an early stop that skips the test. Then **h ≥ −7614**. A facing of −7615 would glance.
2. The reflected positive-speed yaw a = 6614 − h is in [6614, 14228]. Its cosine table factor is at least **0.205610409** to the displayed precision. This turn by itself always contributes positive Z at the speeds here.
3. Suppose the next three sign-changing turns have the normals of 997/1001, 1197/1198 and 1189/1190, in that order, with no intervening heading changes. The unsigned final facing is 40204 − a. Its sine index is between 1623 and 2099. The largest westward factor at negative speed is about **0.606731**.
4. For every finite binary32 final signed speed from −496 through 0 and starting X in [993, 7000], the intended quarter-step on the 1510 grade has **X strictly greater than 919**. This misses the projected X edge of 903. The extreme corner of this bound computes to X 919.005493. The result concerns the unmodified probe. An intervening lower push, a different movement formula or a different sequence needs a separate argument.

The 496 is a generous bound for this calculation. It is neither a measured PSS charge nor a threshold that guarantees success above it. At this stage the PSS audit passed with all 38 then-current modules integrated, six allowed foundations and no project-local axioms.

## First controls on the 997 exit

Return to the [original approach](early-ground.md#controller-alternatives). Keep fast44 through 3625, use C-up (−38, −128), (0, −120), then center. Wall 1140 gives +331.883850, facing +13013 on 3657. Mario reaches freefall at 997 on 3670 with +318.883850 at Y −3021.744873, 652.745 units below the direct launch.

The [controller check](east-control.py) varies one sample at a time from 3657 through 3670. It covers 256 subsets of B, Z, L, R and the four C buttons, nine sticks with axes in {−120, 0, 120}, and A up, held or released from held. All **96,768** immediate movements matched neutral in position, velocity, speed, action, floor, facing and the two camera-related bits. Camera yaw can still vary. A pause and resume was separately checked at each sample under both fixed A histories.

On the centered prefix, all **65,536 unbuttoned raw sticks per A history** on 3671 keep freefall, push on 917 and increase Z by at least 139.522. The best speed is +319.033844 at (26, 127). With the stick centered B gives +46.65 and Z alone gives zero. This is a fixed-prefix result.

## Other turn choices

A [separate finite JP calculation](east-bound.py) varies all 65,536 incoming facings and either speed sign. There are 18,062 headings per sign passing all four ordinary angle tests. The direct probe from X ≥ 993 and Z ≤ −5614 fails the X or 903 plane condition at magnitudes up to 496. This wider calculation uses the static geometry and the JP tables outside Rocq.

Fix the measured +11589 departure and keep the last three turns. Inserting one additional sign-changing reflection from any of 606 static wall faces in any of four slots gives 2,424 possibilities. Of these 898 pass the angle tests and 62 can reach the X limit even when each component independently gets the most favorable speed in [0, 334]. The best 903 plane value among those is −53.286, short of −50. Replacing only 1001 or only 1198 also gives no qualifying heading. Replacing only 1189 leaves 20 angle candidates, including 1044 and 1186. All 20 are too far toward positive Z for a straight return without a large extra displacement. Their minimum vertex Z is −4825, at least 789 units from the required Z ≤ −5614, and all resulting movements have positive Z.

## Varying both the approach and one later wall

The [second screen](east-legs.py) allows every initial outgoing yaw from 6614 through 14228 and one inserted or replaced turn after 1140. As before, it keeps the other turns in order. It allows any static wall with a vertex at Y ≤ 0 as the changed wall. Each leg uses the rectangles enclosing the projected faces. Allow any nonnegative distance along the tabulated direction and up to **400 extra units in each coordinate per leg**. The last wall must also let Mario approach X ≥ 993 and Z ≤ −5614 with that allowance, given the final velocity signs. These are generous search assumptions, without a proof that actual collision displacements always obey them.

With a final speed cap of 310, no possibilities remain. At 334, four faces pass those filters. The yaw ranges below give extrema of retained candidates, with no assertion that every intermediate yaw passes.

| Change | Yaw leaving 1140 | Inward normal dotted with incoming travel direction |
| --- | ---: | ---: |
| Replace 1189 by 966 or 978 | 12429–12509 | +0.9714 to +0.9733 |
| Insert 907 or 908 between 1198 and 1189 | 9577–9746 | +0.5002 to +0.5149 |

**All four are moving away from the proposed face along its normal.** A conventional approach from the road side would have a negative dot product. A push while moving away, a large displacement from other contacts, a different action, or changing more of the sequence would need separate treatment. This check is outside Rocq. The [follow-up controller replays](second-turn.md) replace the +37.07 eastward velocity at 1001 with +228.950 on the balanced 1000 turn and +259.343 on one 1054 turn.

## Reproduction

Use the [guide’s variables](../../docs/guide.md) from the workspace, the [local JP surface dump](../late-1042/search/README.md#local-inputs) for the angle calculations, and the [full PSS audit](../../docs/guide.md#checking-the-speed-proof) for Rocq. Omit `--sweep` for the shorter replays.

```powershell
$study = "$pss/instrumentation/fast-reset"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B "$study/east-control.py" $movie --sweep
& $python -B "$study/east-bound.py"
& $python -B "$study/east-legs.py"
& $python -B "$study/west-gap.py" $movie --sweep
& $python -B "$study/east-brake.py" $movie --sweep
```

# The final backward walk before C-up

**The controller can change the return direction at fixed speed. No tested return reached nim’s T11 or collected the box star.** The fast rear-wall sidestep sends Mario straight up the chute at −376.783966. A west turn gives a choice of angles at −361.883850. A delayed east turn gives positive facing at −354.183807. An ordinary turn without a wall-induced facing change also has a [conditional speed limit](#what-rocq-checks) for the two known 1186 departures.

nim found the T11 overlap. Kieran made the reference recordings. These JP Wafel tests start with the prepared castle approach, normal window entry and the [floor 982 input sequence](../east-charge/README.md). All movement inside PSS comes from the controller. A is up throughout or held from before the warp. Saves only repeat an input prefix. Samples count completed updates on the aligned movie timeline.

## A controller comparison

[Replay the two inputs](camera.py) · Use [fast44](../air-1044/starts.py) after the −401.120728 release at 3584. On 3606 Mario is against 735 at X −5825.849, Z 6475, speed −384.883972 and facing −32768. Keep the template through **3624**. Vary only the stick at 3625. On 3626 press C-up with (−34, −128), on 3627 use (0, −120) and then center the stick.

| Stick at 3625 | Camera yaw after 3625 | Facing and last push at 3626 | Motion at 3627 |
| --- | ---: | --- | --- |
| (−128, −128) | −1574 | −4096 on 698 | −361.883850, facing −32768, back into the room |
| (−35, 47) | −3150 | −5503 on 773 | −361.883850, facing −5503, through the chute |

After 3625 both have the **same position, velocity, speed, facing, floor, action, action state and action argument**. Mario is at (−7122.631, −4587, 4168) facing −6144. Camera yaw changes how the next stick is interpreted. In the first case the [wall sidestep](../controller-routing/README.md#what-changes-speed-and-direction) supplies facing −32768 and Mario stops at 3634. In the second he clears the corner and keeps his walking heading. Both A histories reproduce the split.

The second line turns on 1190 at 3690 and 1042 at 3693. On floor 1508 at **3695** it reaches X 1782.720093, Z −5629.255371, only 1.93 horizontal units from the [prepared approach](../before-1190/README.md). Its −293.883850 and yaw −11489 fall short of −314.696167 and yaw −7505 by **20.812317 speed and 3984 yaw units (21.88°)**. It touches 1190 and 1189 at 3696, leaves at +292.883850 and yaw −10161, then returns to 1041 at 3699. The previous camera refinement is closer at the same speed.

[Full stick check](prior.py) · Each A history tests 65,536 raw stick pairs on 3625. Among walking results there are 446 facings and 478 combinations of facing, camera yaw, position, speed, floor, action state and argument. Continue one representative per combination with each of six C-up sticks and the template's 3627 input. Of 2,868 continuations per history, 167 meet the mouth test at 3627, giving 102 distinct position, speed, facing and floor combinations. Follow through the first departure from deceleration, magnitude below 275 or sample 3800. No 903/1034 pair appeared. Equal grouping fields need not imply identical later play.

## Timing and returns

[Timing screen](walk.py) · [Follow-up](follow.py) · From the same release, try C-up on each walking update 3607–3626 along the west prefix and 3608–3611 on an immediate east turn. The nonzero sticks give 7,784 predicted intended angles. Take one stick per predicted facing after the 2048-unit walking limit, then check the actual walking action and facing. The initial screen with inherited A tested 9,745 cases. Use (0, −120) on the next update, then neutral. Keep decelerating returns with magnitude at least 310 crossing Z ≤ 4067 at X between −6869 and −5845 and Y above −4600 within the next 26 updates.

| C-up sample | Mouth sample | Kept inputs | Distinct mouth readings | Signed speed | Facing |
| ---: | ---: | ---: | ---: | ---: | --- |
| 3607 | 3614 | 327 | 188 | −376.783966 | 0 |
| 3608 | 3615 | 163 | 39 | −375.683960 | 0 |
| 3611 | 3618 | 363 | 54 | −372.383942 | 0 |
| 3626 | 3627 | 354 | 354 | −361.883850 | −8192 to −4856 |

All 1,207 kept inputs use the west prefix. The 635 distinct readings count sample, XYZ, speed, facing and floor. Both A histories reproduced every retained reading. The follow-up checks the 903 then 1034 push at a common point on each subsequent update through the first exit from deceleration or 3800. No pair appeared. These checks cover the displayed prefixes, grouping choices and time limits.

* C-up with (−128, −128) at 3607 gives 1135 → 1007 → 1204 → 1015 → 1201 → 1026 → 1184 → 1186 → 1048, using the last push on each turn. On 3679 the 1186 turn gives **−311.783966, yaw +24912** at X 2207.715, Z −4596.772. Mario moves toward increasing Z. The [tested finish](../exit-1186/README.md) needs decreasing Z, +319.696167 and yaw −20519 around X 2201.92 and Z −4782.70. Ordinary reflections preserve even yaw on this straight return.
* Waiting until 3612 allows an angled departure, but the west wall can stop Mario. The normal fast44 walk reaches 737 at 3613, follows the side and then contacts 698. A later C-up after clearing that corner avoids copying the sidestep heading.
* Among the 354 angled returns, 47 turn on 1186 and 43 on 1189. The fastest positive 1186 turn gives +294.883850 at yaw −5474. Requiring both X and Z to decrease leaves +265.883850 at yaw −16725. The largest magnitude on 1189 gives −302.883850, yaw +28665 at 3686. Restricting to positive departures toward decreasing X and increasing Z gives +294.883850 at yaw −6514 with C-up stick (−59, −128). Counts use each return's last logged push on sign-changing updates and can overlap.

Even the 302.883850 magnitude is below the [direct ground-step bound](../../docs/t11-facing.md) of 305.959595 for touching the pair from X > 993 and Z < −5614 under its assumptions. Continuing to lose one per update cannot repair that gap. The bound does not cover all ways of reaching T11.

## Other actions and the opposite corner

[Inputs and tests](alternatives.py) · A delayed east turn works where the immediate one failed. Use fast44 through 3609, (−17, −128) at 3610, then the listed EAST sticks. Mario sidesteps at 733 on 3621. C-up at 3633 yields **−354.183807 at yaw +7782** on 3634. After five chute turns he goes through 1211, 1054, 1015, 1200, 1190, 1042, 1189 and 1041. He leaves 1189 at −282.183807 and yaw +23116 on 3706. Across 2,437 representative C-up choices at 3630–3633 per A history, 41 reach the chute, all after pressing C-up at 3633 and all with positive facing. The search stops at the first exit from deceleration, magnitude below 250 or 3800. There was no T11 pair.

* With inherited A, B on 3626 produces a jump kick crossing at **−362.282715** with yaw −6144. It lands at −360.581604 on 3629. Two moves later the slide has fallen to −99.209793. With A up the same B input produces a different action and crosses at −347.983856. Across four B timings, six C-up timings and 15 sticks per A history, no trial retained magnitude above 300 after 18 more updates.
* Z with C-up on 3626 crosses at −355.304199 and yaw −6142, then stops on 770 at 3631. Walking one more update with (−34, −128) and pressing C-up at 3627 enters a slide and drops below 100 by 3629.

## What Rocq checks

[RearWalk.v](../../proofs/RearWalk.v) feeds [pss_speed_boundary](../../proofs/MainTheorem.v). It checks the 733, 735, 737 and 777 vertices used here on the generated US and JP maps. Its real-arithmetic result is conditional on the movement model. [bounds.py](bounds.py) checks the angular intervals separately using exact fractions of the JP sine-table values. Neither the replays nor an execution of the compiled game are part of the theorem.

* Start against the rear wall at Z 6475, facing −32768, moving backward. The magnitude ceiling 384.971 comes from the recorded east release, 19 optimal ordinary backward air updates and three updates without loss. The [air calculation](../before-1190/charge.py) gives 384.970612. For n movements through the one crossing Z 4067, including k initial walks, assume magnitude at most 384.971 − n − 0.1k. The walking loss at this scale is about 1.100006. The other movement allowance is one per update.
* Use unwrapped yaw relative to the initial facing, mirrored so movement ten has nonnegative turn. Assume at most 2048 units of turn per walk, then fixed heading. The theorem uses the implied bounds from the start and from movement ten, and a fixed heading from movement twelve if k ≤ 12. A sidestep that **rewrites** facing, such as the early yaw-zero exit, can violate these conditions.
* Use the stated per-heading projection bounds. They allow nominal length up to 385. For the first twelve moves when the crossing magnitude is at least 364, the sideways estimates on moves 3–12 use length at least 364 × 0.995 in the direction of motion before wall clamping. A 50-unit radius leaves 2358 across the room and at least 667 between either side and the opening. Assume the normalized side-distance recurrence in the proof, allowing side clamping. Allow 400 extra units back toward the center and 100 extra toward decreasing Z, including pushes and rounding. The coordinates stop changing at the crossing, with zero further motion for any unused indices through twenty.

**Result.** A crossing magnitude above **364.671** would require at most 20 movements, with either at most 18 movements or at most 12 walks. Turning through at most 90° by movement ten leaves at most 2227 nominal units toward the opening in the 18-movement case, or 1484 with the 12-walk limit. Even 100 extra cannot cover 2408. Turning farther spends at least 2546 nominal units going sideways by movement twelve. The side clamp then leaves at most 224 units of ordinary return toward the center in the faster schedules. Even 400 extra cannot cover 667.

The [1186 travel theorem](../exit-1186/README.md#what-rocq-checks) starts with that same crossing movement. For X ≥ 2200 and Z ≥ −4813 under the nine road cuts, unit losses and at most 157 extra travel units, the cheaper +318.760315 example needs **364.760315** at the mouth, a gap of **0.089315** even against this generous ceiling. The +319.696167 case needs **365.696167**. This excludes the specified ordinary turn and road combination for those targets. Other actions, wall heading changes, different starting conditions, shorter routes and cheaper finishes remain open.

## Where to look next

The yaw-zero sidestep already beats both speed requirements. The [follow-up](../fast-reset/README.md) found no steering after that reset. An earlier input can make 1139 determine the reflection after contact with 1135. The resulting turns lose too much time. The [reflection checks](../controller-routing/README.md#which-reflections-can-change-the-result) constrain which ordinary turns can reach the even finish. A separate possibility is to redirect the [fast 1192 return](../bypass-1192/README.md) westward near 1038.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) from the workspace root. The intermediate file stays in the local build directory.

```powershell
$study = "$pss/instrumentation/rear-walk"
$walks = 'build/pss-tyler/rear-walks.txt'
& $python -B "$study/walk.py" $movie $walks
& $python -B "$study/follow.py" $movie $walks
& $python -B "$study/follow.py" $movie $walks --released
& $python -B "$study/camera.py" $movie
& $python -B "$study/prior.py" $movie
& $python -B "$study/alternatives.py" $movie --sweep
& $python -B "$study/bounds.py"
```

Use the [PSS build and full audit](../../docs/guide.md#checking-the-speed-proof) to recheck the theorem.

# When can the controller change the T11 approach?

**The early stick and camera choices change the heading at high speed. Late steering during first-person deceleration does not.** A controller run now reaches exactly +319.6961669921875 with odd yaw, but over 5,900 units west of the useful 1186 strip. The [route inventory](../../docs/t11-routes.md) still has no complete input-only pickup or global exclusion. nim identified T11. Kieran made the reference movies.

These tests use the JP game through Wafel. They start with the existing castle approach, ordinary window entry and the [east rail 982 charge](../east-charge/README.md). The tests use controller input inside PSS, with A either up throughout or held continuously from before entry. Saves are for repeating the same input prefix. No speed, angle, position or action is supplied. The static angle calculations below are separate from the replays and the Rocq results.

## What changes speed and direction

The source references use the local decomp's stock revision 9921382. Signed speed measures forward motion relative to Mario. A negative value points backward. In the ground deceleration routine the horizontal velocity is speed times (sine of facing, cosine of facing). That relation need not hold for slides and sideways air steering.

| Stage | What the game does | What the player can vary |
| --- | --- | --- |
| [Read the stick](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1293-L1309) | The stick angle plus camera yaw sets intended yaw. Normal intended magnitude rises quadratically with processed stick magnitude. | A camera adjustment can make the same stick produce a different desired heading. It acts through the current action. |
| [Freefall](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L216-L250) | The no-turn update approaches zero by 0.35. At full tilt one stick component contributes up to 1.5 along the facing axis and the other up to 10 sideways. The routine then subtracts 1 above +32 or adds 2 below −16 for ordinary freefall. | With no wind and full backward input a large negative speed loses about 0.85 magnitude. At high positive speed full forward input can gain about 0.15. Sideways steering costs thrust. B or Z can [change action](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L525-L549). |
| [Walking](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L434-L465) | Walking adds 1.1 to a nonpositive speed, caps positive speed at 48 and can turn toward the intended angle by up to 2048 units (11.25°) before slope acceleration. | A backward walk on flat ground lets Mario turn while keeping most of his speed. Extra walking takes time and costs speed. |
| [Wall sidestep](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L670-L708) | The sidestep branch stores wall yaw plus 32768 in the action argument. [Beginning to brake](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L501-L514) can copy that into facing. [Standing against the wall](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_stationary.c#L487-L507) can pass straight into another action. | At the rear wall 735 the saved heading is zero. Change the last walking contact or avoid that sidestep to retain a different heading. |
| [Slide camera](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/camera.c#L2507-L2518) and [input flags](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1373-L1392) | C-up can set a request that becomes the first-person input flag on an eligible action. The request can persist after the button is released. | The sample of the C-up press matters. Reading the flag is more informative than looking at the camera view. |
| [Deceleration](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1116) | While that flag stays set, the ordinary slide, attack, walk and crouch choices in this action are skipped. [Speed approaches zero by one](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L420-L431) and [horizontal velocity is rebuilt](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L374-L382). | Change the entry to this action or force a different movement outcome, such as leaving the ground. Stick input can still affect later camera or air states. |
| [Ground movement](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L258-L346) | Four quarter steps scale horizontal motion by the floor normal's Y component. A drop over 100 can cause freefall. A wall push need not cause a turn. On the tested very slippery surface an eligible final wall result triggers a [reflection](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L89-L105). | The chosen wall normal and incoming facing decide the reflected facing. Sliding the contact along the same plane alone cannot change that angle. |
| [Slide movement](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L159-L275) | The stick steers the slide vector relative to stored slide yaw. Slope and friction then act. Current movement and speed are computed before the stored vector is limited to 100. | A fast edge departure after one slide update can use the high velocity. Staying in slide can lose it. A [landing](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1760-L1788) can select sliding before the first-person check. |

## Controller tests

[inputs.py](inputs.py) replays the named routes with both A histories. The full stick sweeps use inherited A. Sample numbers follow the aligned movie timeline.

**An exact speed with a different heading.** Take the `inner` inputs from [the existing templates](../air-1044/starts.py). Use (11, −33) at 3602 and (113, 18) at 3603. Keep C-up with (−38, −87) at 3626, (−31, 53) on 3627 and center after that. Change just the camera button on 3604 for the other two runs.

| Button added on 3604 | Speed and yaw at 3627 | Speed and yaw at 3666 | X, Z at 3666 |
| --- | --- | --- | --- |
| None | −358.696167, −7059 | **+319.696167**, +3111 | −3738.620, −4015.188 |
| C-left | −358.696167, −7427 | **+319.696167**, +3479 | −3520.494, −4181.333 |
| C-right | −358.696167, −6474 | **−319.696167**, −15492 | −2653.553, −3790.260 |

This is a way to change direction at fixed speed magnitude. It changes subsequent wall contacts and can reverse the sign. The [1186 target](../exit-1186/README.md) is around (2201.920, −4782.700), +319.696167 and yaw −20519. Another controller prefix, start 4100, gives +319.696167 at (−708.042, −6086.641) with yaw +21564 at 3668. Neither solves the approach.

* **Early C-up at the back of the room.** From the [even route](../even-1189/README.md), vary every raw stick on 3607 with C-up and keep the 3608 stick. All 65,311 sidestep cases give yaw zero and −376.211304 at 3608. The other 225 stop in first person. Positions can differ. This explains why stick changes here can select another wall later while failing to change the initial angle.
* **Later C-up on the angled return.** From the first row above, vary every raw stick with C-up at 3626. Among walks retaining −359.696167 there are 429 distinct facings between −8192 and −4096. Continue one representative per facing. Of those, 151 remain in deceleration at 3666 with **positive** +319.696167. The closest to the refined 1186 point is still 4,865.48 units away. This sampling does not establish later equivalence of every stick sharing one facing.
* **Late steering after 1008.** At sample 3653 on the even route all 65,536 raw sticks with no additional buttons give identical position, velocity, speed, facing, action and floor on that update. This says nothing about future camera history. The separate [61,440 button holds](../air-1044/README.md) also preserved the tested late ground states.

## Which reflections can change the result?

[turns.py](turns.py) uses the 606 wall triangles in the local surface dump, their normals and the JP trigonometric tables. For the following checks assume completed ordinary ground updates, no heading changes except eligible final wall reflections, and no sign changes except those reflections. Nonturning pushes can still move Mario. The checks use signed 16-bit facing, including the low four bits omitted from the movement lookup.

1. **Yaw parity.** On a turn the new yaw is twice the wall yaw minus the old yaw modulo 65,536. Even stays even and odd stays odd. With yaw zero at the mouth, the −7553 turn and −20519 departure cannot be reached exactly by ordinary reflections. The even −7554 finish and −20470 departure on the other line survive this test.
2. **Speed fraction.** For the measured magnitudes between 300 and 400, subtracting one and reversing the sign preserve the fractional part of the magnitude exactly in binary32. The fast mouth magnitude 376.783966064453125 reaches 319.783966 then 318.783966. It cannot equal 319.6961669921875 without a different starting speed or speed update. This does not rule out a nearby working speed.
3. **Same four walls before 1189.** The turns on 1135, 1008, 1199 and 1194 map starting yaw a to a − 24158. For −7554 or −7553 the required initial facing is +16604 or +16605. At negative speed both point toward increasing Z, opposite the uphill crossing. With yaw zero, replacing just one of these four walls by any static wall never yields −7554.
4. **After 1135 on the even route.** Start at positive speed, yaw 15514, X between −5900 and −5800 and Z between −4400 and −4300. Target negative speed at yaw −7554 in X 1685 to 1941 and Z −5750 to −5580, enclosing the 255 prepared positions. No single turn works. There are 272 ordered triples passing the angle tests. Every triple needs **over 1,129 units of net correction summed across its four legs** under the model below.
5. **After 1007 on [dash](../pre-1186-890/README.md).** At 3652 Mario has −338.211304 and yaw 9468. At 3667 target the prepared +323.211304, yaw −19922, X 1619.873535 and Z from −4268.667 to −4268.232. A single turn would require yaw −5227 modulo 32768 for its normal. That angle is absent from the lookup. The 736 angle-compatible triangle triples require at least **8,253** horizontal units, against **4,953.170** from the 15 speed magnitudes. They need over 3,290 extra units.

**Scope of the two triple checks.** For each turn, allow the departure anywhere in the horizontal bounding rectangle of its triangle expanded by 400 units on all sides. This is an explicit condition. For the even route, write each displacement between departures as nonnegative travel in the signed tabulated direction plus an error vector. Bound the error length below by projecting onto the backward direction and both perpendicular directions, minimizing over the endpoint rectangles. Add those lower bounds. For dash, sum the distances between consecutive rectangles, rounded down separately. Both tests allow repeated triangles. They use the final upper-wall angle condition and do not require the intermediate turns to be physically reachable.

With smaller corrections than the respective limits, **at least five further sign-changing turns** are necessary in each example. One and three fail the checks, and an even number cannot give the desired speed sign. This is a conditional finite calculation outside Rocq. It neither demonstrates a five-turn route nor covers other actions, skipped ground quarters or arbitrary displacements.

## Next controller search

The [follow-up on the last two walking inputs](../rear-walk/README.md) found 478 combinations including camera yaw and contact for 446 walking headings at 3625. The same C-up stick can produce opposite outcomes after identical position, velocity and facing. None of the tested returns reached T11. The [conditional rear-turn limit](../rear-walk/README.md#what-rocq-checks) favors retaining the fast rear sidestep while changing the next bend.

Prioritize the even target. Vary the flight, camera and final walking contact before the 1135 bend. Keep the full yaw, speed sign and fraction, position, action, camera flag, slide yaw and wall order. Score the actual X and Z components together. A different first reflection or an early transition out of deceleration can change what is possible. Check a promising approach through the 903/1034 pair, landing, box break and use of that box's child star. The [1192 bypass](../bypass-1192/README.md) remains an independent alternative.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) from the workspace root. The angle test also needs the [local surface dump](../late-1042/search/README.md).

```powershell
$study = "$pss/instrumentation/controller-routing"
& $python -B "$study/inputs.py" $movie --sweep
& $python -B "$study/turns.py"
```

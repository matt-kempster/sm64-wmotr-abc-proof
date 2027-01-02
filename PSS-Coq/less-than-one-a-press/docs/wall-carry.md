# Can Mario use the speed he had against a wall?

**Yes, if the next action still uses it.** A freefall can carry almost the entire charge. A ground slide can lose most of it even when the speed display looks better. The long uphill climb keeps restoring a small slide velocity. It offers precise positioning where the [wall and slope line up](wall-climb-map.md).

## One stick change, opposite directions

Follow Kieran’s opening and the [east charge](../instrumentation/east-charge/README.md) with A already down. On sample 3583 Mario lands on 982 against wall 768 at −400.000214. Keep A held. On 3584 change only the horizontal stick. On 3585 give **both** runs (−15, −120). The two runs use identical inputs again from 3585 through 3608.

| Stick on 3584 | Action after 3584 | Speed display on 3584 | Horizontal travel on 3584 | Speed display on 3585 | Horizontal travel on 3585 |
|---|---|---:|---:|---:|---:|
| (+8, −128) | Freefall | −401.120728 | 0.054688 | −400.265961 | 400.266907 toward +Z |
| (−7, −128) | Stomach slide | −401.121643 | 0.224609 | +85.329597 | 84.791322 toward −Z |

* **+8.** Two wall pushes limit travel. Mario steps off the rail and the sample ends in freefall with zero vertical velocity. The stored slide vector has length 100, yet the air action uses the large signed speed. He clears the wall on 3585.
* **−7.** Four pushes keep him on 982. His slide vector has already been capped and reflected, leaving about 90. He clears the wall on 3585, still in a stomach slide. The game uses that smaller vector. He gains **112.770** in height along 982 → 981 → 983 → 984 before reaching freefall on 3601 at Y −3812.473 and speed +32.880. There is no further wall push until 1067 on 3605, on the way down. He lands on 1412 on 3608. This happens **before** breaking the box and starts on the charging rail. It gives no new height record after the box break.

The speed display is the signed forward speed. Horizontal travel here is the straight-line distance between consecutive X/Z positions, including the effects of all wall pushes. The sign of the display describes facing relative to motion. It does not name a compass direction. [The movement rules](wall-hug.md) explain which velocity the following action reads.

## The two wall pushes inside sample 3584

**The +8 route touches the wall and takes off during the same stomach slide.** The JP replay records freefall land at the end of 3583 and freefall at the end of 3584. The intermediate action follows from the game code. The input flags are 0x89, including A held and `INPUT_ABOVE_SLIDE`. The backward speed makes `common_landing_cancels` request `ACT_BEGIN_SLIDING`. Facing −32758 differs from downhill −102 by 32656, so the game chooses stomach slide. Its takeoff action is freefall.

The [calculator](../instrumentation/fast-reset/charge_strip.js) reconstructs these quarters from the [landing](../instrumentation/east-charge/observations.csv), full stick at intended yaw +173, and static PSS triangles. The initial body check at Z −1828 is exactly 50 units from wall 768 and makes no displacement. Each ground quarter aims for Z −1728.352417. The lower probe misses. The upper probe pushes Mario **99.647583 units back** to Z −1828 each time.

| Ground quarter | X after movement | Truncated X | Floor height | Result |
| --- | ---: | ---: | ---: | --- |
| 1 | −5742.015137 | −5742 | −3925.243164 on 982 | Wall hit, continue |
| 2 | −5741.987793 | −5741 | −8191 on 1653 | Leave ground |

The second return value wins. `common_slide_action` skips the [ground reflection](wall-hug.md). The stored slide components are already (+0.027591, +99.999992), but freefall inherits −401.120728. On [3585 of this continuation](../instrumentation/skip-1008/observations.csv), the stick points at yaw −823. The first air quarter reaches Z −1727.933472, just past the wall’s far limit of −1728. The calculator checks all static walls on all four quarters and reproduces the recorded 400.266907 units of travel. The east-charge table takes a different stick on 3585.

[WallTakeoff.v](../proofs/WallTakeoff.v) checks the local binary32 arithmetic, the selected triangles, and the relevant branches of the generated JP code. The checks start from measured landing fields and the controller input. The calculator separately checks for competing static surfaces. The replay establishes controller access. A formal execution from the window warp through the entire collision search remains open.

## The two slides after the box break

In both controller histories the rollout breaks the box on 4245 and the star stays active.

* **[Uphill on the west wall](west-rhythm.md).** The stomach slide touches 785 and then 1130 on **350 consecutive updates**, 6760–7109 inclusive. From the end of 6759 to the end of 7109 Mario gains **126.678711** in Y over **897.355** horizontal units, summing the individual movements. Each update ends with a stored slide length within one millionth of four. His last contact reads +2.593 and he travels 2.569. Once the wall ends, the next two movements read +2.763 and +1.657, traveling 2.739 and 1.642. This run peaks at Y −3906.934 on 7111, **680.066 above the finish room floor**.
* **[Downhill on the east wall](wall784.md).** On 6684 Mario stores 27.567 while traveling only 12.489 along 784. On 6685 his X velocity reverses from +24.180 to −22.593. The display reads −28.148, stored length is 25.333 and travel is 13.296. On 6686 he is clear and moves 25.710 at −25.921. Those two updates cost 3.329 in height. The later uphill turn recovers only 3.308 from a much deeper dip.

## A fast correction near nim’s T11

Follow the +8 branch above. Keep the stick centered on the following stretch. All the wall pushes on 3700 occur within **one deceleration update**. Mario turns from facing +2542 to −12966. His horizontal velocity changes from (+69.109, +279.533) to (+271.768, −92.098). The first two movements after 3699 gain 77.842 in height, but take him east of the target.

| Sample | Floor and contact | Action | Signed speed | Horizontal travel |
|---|---|---|---:|---:|
| 3699 | 1504 | Decelerating | +287.949 | 278.116 |
| 3700 | 1511, one push on 1034 and four on 1038 | Decelerating | −286.949 | 209.874 |
| 3701 | 1503, clear | Decelerating | −285.949 | 279.081 |
| 3707 | 1510, one push on 1037 | Decelerating | −279.949 | 251.273 |
| 3713 | 1510, clear | Decelerating | +273.949 | 269.243 |
| 3714 | 1653 below the road | Freefall | +272.949 | 134.225 |
| 3715 | 1653, one push on 903 | Freefall | +271.599 | 306.582 |

On 3714 Mario is at (933.444, −2368.881, −5588.695), yaw −12126 and vertical speed 0. He is **18.342** horizontally from the T11 reference at (919, −5600). The [cheaper launch from 1033](t11-clock-link.md) is a different destination near (680.34, −2348.819, −5775.43). Its center is **314.534** horizontally away and **20.062 higher**. It needs a fresh grounded butt slide, facing −13872 through −13857 with the matching velocity for the tested +268 to +269 finishes. The fast pass is already airborne below that rail. The slow wall climb would need a separate way to regain speed.

The [short corner approach](../normal-entry/corner-inputs.csv) also reaches 1510, this time on Mario’s backside. It touches wall 1037 on each of the last two movements and ends at (998.373, −2368.903, −5618.998) at +64.693. The [last quarters](../normal-entry/corner-quarters.csv) show where the wall pushes him. This is another way to line up near the first launch, still well short of the speed for the [tested landing and relaunch](twin-cuboids.md). Neither approach demonstrates a sustained speed-four climb here.

## Check the comparison

Run [wall_carry.py](../instrumentation/fast-reset/wall_carry.py) from the PSS project with the existing local [west](west-rhythm.md), [east](wall784.md) and [pass](t11-rails-jp.md) input archives.

```powershell
& '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe' -B instrumentation/fast-reset/wall_carry.py
```

The JP Wafel calculator starts each replay at the level menu, uses the normal stage spawn and follows the window-warp input histories from sample 34. It supplies no Mario state and verifies inherited A with no new press. The script checks the west input digest, the archived east retreat coordinates and velocities, and all 3,762 archived positions, actions, pushes and speeds of the pass. The changed-stick run agrees with the pass through 3583. The [independent JP emulator comparison](t11-rails-jp.md) covers the pass. The archived JP recording of the changed-stick run also matches in action, facing, forward speed, position and floor height through 3608. Wafel supplies the additional velocity fields, input flags and push identifiers. Run `node instrumentation/fast-reset/charge_strip.js` for the static reconstruction. These histories leave other controllers and the global climb limit open.

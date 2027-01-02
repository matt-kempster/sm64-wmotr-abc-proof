# A delayed landing after the wall-assisted approach

**Mario can use both techniques in one controller run.** The extra air movement lets him move farther sideways while charging. He still needs more returns to clear wall 768 at speed. Two approaches then reach the same freefall, **18.235 horizontal units** from the T11 reference. The original pass came within 18.342. Neither route breaks the box.

Kieran supplied the opening, and nim identified T11. The JP calculator starts with A already held at the ordinary slide spawn. It uses no supplied poses, state edits or intermediate state loads. The seven-return approach was subsequently recorded and checked on the JP emulator for the comparison below.

## Watch both routes

The two silent comparison videos are local files in the workspace under `build/pss-tyler/delayed-comparison/`. Both show JP gameplay recorded with Mupen64Plus. The left side is the original charge. The right side uses the wall approach, delayed landing and **seven** more returns. Both hold A through the entire course.

* **`PSS-982-delayed-highlights.mp4`** starts with both runs on sample 848. At 1.97 seconds the original stick moves to (−102, −53) while the new one goes neutral. At 13.03 seconds the view switches to matching the final releases. In the one-eighth-speed replay, watch the right side at **24.30 seconds**. On sample 4060 the X velocity is +8.454436 but Mario moves only 2.113770 units east before landing. At **28.30 seconds** both routes step off the rail for the last time. At **32.03 seconds** both miss the T11 wall pair.
* **`PSS-982-delayed-full.mp4`** shows a continuous 3,716-frame comparison at 30 frames per second. The left runs from 34 through 3749 and the right from 525 through 4240. The extra 491 updates on the combined route put it 16.37 seconds ahead on its own clock. This alignment leaves out part of the shared opening on the right and 46 late updates on the left. Both final releases are at 1:58.33. The two T11 passes are at 2:02.67.

The [archive checker](../instrumentation/fast-reset/wall_delay_capture.py) compares all 3,762 original and 4,207 combined inputs with the pad files, checks the ordinary spawn, then checks action, facing, speed, X, Y, Z and floor height against the captured game at every controlled update. The original controller history and the combined one are identical through sample 906. The comparison uses that shared opening up to sample 899. The two independent captures are byte-identical on 900–906 and first differ on 907. Matching images at the recording joins and matching capture ticks keep the source frames aligned with the logs. The extra velocity fields and wall numbers in the overlay come from the calculator. This check covers the seven-return line. The eight-return alternatives are still calculator results.

With the source captures installed and `delayed.csv` exported, run `python -B instrumentation/fast-reset/wall_delay_capture.py` from the PSS project. The video files and source captures stay outside Git.

## The first landing

Take the [short bounces along 768](wall-charge.md). They move Mario 40.678 units east on floor 982 before charging. There are two ways to add the [delayed return](../instrumentation/oblique-982/README.md).

* **Copy the old seven sticks.** On 4053 this lands one movement too early. Starting them on 4055 instead gets Mario 18/4096 above 982 on 4059. He lands with +8.454436 X velocity on 4060. The slide launches him at −399.688110 with +8.411832 X on 4061.
* **Share the turn between landing and launch.** Follow the wall-assisted inputs through 4056, then use the five sticks below. On 4060 Mario lands with just +5.176506 X, leaving more speed for a ground turn. Now he can leave with more than 400 speed and over 8.45 eastward velocity. The next movement still cannot carry him through the wall.

| Sample | Raw stick | Action | X | Signed speed | X velocity | Z velocity |
|---|---|---|---:|---:|---:|---:|
| 4057 | (−22, −122) | Land | −5742.341 | −399.999207 | −1.376201 | +399.999207 |
| 4058 | (14, −82) | Launch | −5741.996 | −401.079315 | +0.694120 | +401.078705 |
| 4059 | (−83, −126) | Stay in freefall | −5746.785 | −399.991638 | −4.788128 | +399.999451 |
| 4060 | (41, −74) | Delayed landing | −5745.491 | −398.976257 | +5.176506 | +398.968781 |
| 4061 | (22, −101) | Launch | −5741.292 | −400.013763 | +8.452197 | +399.924469 |
| 4062 | (−106, −40) | Land again | −5742.014 | −398.125519 | −0.962776 | +398.238037 |

All six positions have Z −1828. On 4061 the ground movement uses uncapped velocity, while the slide vector has already been reduced to about (+2.113, +99.978) for future sliding. Freefall rebuilds its own movement from signed speed, facing and the next stick. The 4061 X velocity of +8.452 is **neither an 8.452-unit displacement nor a guaranteed velocity on 4062**. In this run X movement on 4061 is +4.199219, and on 4062 it reverses.

## What actually gets out

The [wall calculation](charge-strip.md) distinguishes stepping off the floor from clearing the wall. In this geometry a forward Z component above 400.000244 on the **next air update** can miss the wall’s first check. The ordinary two-air-update delayed return alone cannot do that under the [delayed speed assumptions](../instrumentation/delayed-limit/README.md). We can charge again, or travel along the wall looking for its end.

Count returns from 4062. Each return adds a landing and another takeoff. All the ordinary launches here are at Y −3925.243164 and Z −1828. Read across each row to see how the controller changes the movement in freefall.

| Recording | Returns | Launch sample | Speed | Facing | Launch X velocity | Next X velocity | Next Z velocity | Result with the following sticks |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| delayed | 7 | 4075 | −400.912567 | −32768 | +0.156512 | −1.147949 | +400.052643 | 695 and 780, near T11 on 4205 |
| near | 8 | 4077 | −401.115112 | −32758 | +0.248799 | −1.071724 | +400.256470 | 695 and 781, near T11 on 4207 |
| angled | 8 | 4077 | −401.027679 | −32707 | +2.476126 | −2.028219 | +400.074371 | 695 and 780, speed −386.525 on 4092 |
| wide | 8 | 4077 | −400.875427 | −32656 | +4.337456 | +4.295337 | +400.002350 | 695 and 696 stop Mario on 4092 |

The eight-return lines all use (13, −128) on 4063, then five pairs of (−8, −128) and (8, −123). The last three inputs before the 4077 launch are (−18, −68), (14, −73), (−12, −116).

* **Wide.** Use (27, −88) on 4077. Mario moves only +1.077637 in X while the wall holds Z fixed. X is now −5741.036133 and the stored slide vector is (+1.081996, +99.994141). With (0, −128) on 4078 he actually moves **+4.294922 in X and +400.002441 in Z**. That covers 400.025499 horizontally, with no wall contact. Copying the old downstream inputs after this point sends him too far east. The first-quarter Z check cleared the boundary by only 0.000610 in position.
* **Angled.** Use (16, −70) followed by (−57, −128) through 4092. The pairing keeps speed. With the original follow-up he still misses T11 by 764.791 over the measured return.
* **Near.** Use (9, −76) then (−19, −128) through 4092. Restore the old pass inputs with a 493-sample offset. On 4096 choose (58, −20). This gives −382.942993 on landing. The original C-up stick (−35, −116) on 4119 turns him to −5830. The ten-unit facing change at launch falls inside the same sine and cosine bin as the old facing. It also affects which stick angles are read in the air.

The separate **east** line holds (127, 0) from sample 4061 after the copied delayed landing. Mario does get around the wall. On 4085 he reaches X −4956.192, Z −1568.660 via 763 and 769, still moving at −346.693. He is already at Y −4984.244, 397.244 below the room floor and descending at −75.

## When two approaches become one

The seven-return line and the eight-return **near** line use different final collisions on the way into the room. They agree on all logged movement fields for 122 consecutive updates, samples **4117–4238** and **4119–4240** respectively. The first match is walking at (−6877.982, −4587, 4223.151), speed −360.942871, facing −5830. Position, velocity, action, walls, camera yaw and stored slide fields agree. Other game state can differ.

There is a second way to match. On the eight-return line choose (−24, −13) on 4096. That preserves landing speed but gives camera yaw −3103 on 4118 instead of −3141. Use C-up with (−37, −122) on 4119 to compensate. This line agrees from 4122 onward. In contrast, (−27, −12) on 4096 with the original C-up stick reproduces the old 18.341871 pass.

All three closer lines reach **X 933.399902, Y −2368.881104, Z −5588.812988** in freefall at +272.942871, facing −12126. The 18.234759 distance uses the same (919, −5600) reference as the old pass. The closest sample to the separate target on 1033 at (680.34, −5775.43) is 149.005 away. These are distances at completed updates. [The next quarter-step](wall-delay-turn.md) explains why the near pass fails. Count this as one new ending, even though several different input histories produce it.

## Reproduce

Use the [static tables](../instrumentation/fast-reset/t11_static.js) and local pass input archive described in [the wall-assisted run](wall-charge.md). The [calculator](../instrumentation/fast-reset/wall_delay.js) searches selected charge timings, with a restricted set of full-stick eastward turns. Its first air check keeps the fastest qualifying stick for the delayed landing. Its projection toward 695 holds camera yaw fixed. Those choices can miss other routes. [The replay checker](../instrumentation/fast-reset/wall_delay.py) uses the real camera and collision updates from the JP physics calculator, checks the original 22 delayed samples and rebuilds each new branch from spawn.

```powershell
node instrumentation/fast-reset/t11_static.js --check
node instrumentation/fast-reset/wall_delay.js
& '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe' -B instrumentation/fast-reset/wall_delay.py --export
node instrumentation/fast-reset/charge_strip.js --combined
```

The optional export keeps the full stick, button and movement logs under `build/paired-982/` locally. Each CSV starts at sample 34. The complete set of cases is `early`, `delayed`, `east`, `wide`, `straight`, `near`, `compensated` and `angled`. A search miss in these histories does not rule out other controller actions, release angles or approaches to the box.

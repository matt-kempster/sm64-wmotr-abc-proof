# Can a fast freefall set up a higher airborne butt slide?

The 982 return can put Mario above the guardrail or preserve speed through a landing. In these tests he never did both together. The highest first airborne butt-slide update in this batch was at Y −3757.317. That leaves him over 1,400 units below the [1509 approach](late1509.md) at Y −2347.378. The fastest slide entry in this batch reached +230.527939, below the [earlier 984 example](land-drop1191.md).

## Which lips can he leave at 306 or more?

The forward calculator started from 291,373 archived controller rows, following ordinary deceleration for up to 160 updates while starting speed magnitude was at least 250. It stopped at the first drop or unsupported result. In 21,456,372 modeled updates it found 160,179 drops at Y ≥ −3300, or 128,562 distinct combinations of position, signed speed, facing and floor. Of those, 2,498 had speed magnitude at least 306.

| Floor at previous completed update | Last supported quarter-step | Distinct fast drops | JP starts tested per A history |
| --- | --- | ---: | ---: |
| 1456 | 1455 | 2,147 | 6 |
| 1481 | 1481 | 310 | 7 |
| 1483 | 1483 | 41 | 5 |

The two floor numbers for the first row are from the same movement. Mario crosses the triangle boundary during the update that sends him over the edge. We checked the last supporting quarter-step on all 2,498 paths.

The JP sample uses the minimum and maximum X, Y, Z, signed speed and yaw in each group among seven input archives with replay support, keeping a single representative when they coincide. Each of the 18 controller prefixes matched its projected freefall exactly. From each we tried center, 16 full-stick directions relative to Mario’s facing, B and Z. Only 13 of the 342 trials per A history reached a non-airborne action within the test window. All were ground pounds ending at zero speed on 1003, 1004, 1168 or 1169.

## Could another landing lead to a slide?

The [freefall approximation](land-drop1191.cpp) took the 128,562 distinct drops and tried center or one of four cardinal directions relative to facing, independently for the first three polls and the rest of the fall. It skips duplicate suffixes when the fall ends in at most three polls. It stops at wall knockback and omits some interactions such as ledge grabs. Of 3,213,174 trials, 548 predicted a landing from 90 distinct starts. All followed reflections on 1037 then 1190. The highest predicted landing was at Y −3757.021.

We replayed the 368 trials that successively improved the projected speed magnitude for each start and destination floor. All 368 landed in JP. After landing, we varied the first poll between neutral and the four relative cardinal directions, then centered for two more polls. Of 1,840 trials, 470 entered airborne butt slide. The fastest left 984 on sample 3744 with raw stick (−8, 124). Speed and horizontal velocity magnitude both measured 230.528. The supplied direction in the projection is only a way to select the nearest full stick given the camera. All JP results come from actual pads.

We also continued the [122 drops near 1509](late1509.md) through the fall. Center and eight full-stick directions produced 183 freefall landings, 90 ledge grabs and 825 trials without a non-airborne action in range. Even the highest of the landings or grabs was at Y −3756.176. The same five follow-ups on these 273 contacts gave zero airborne butt slides. Pressing B on the first airborne poll gave no contact in range. Z grounded Mario on 1176, 1023 or 1033 in all 122 cases with speed zero.

Counts above are **per A history** for JP replays. Inherited A and A up gave the same counts and extrema. We used Kieran’s opening through the normal PSS warp. No A press, action edit or heading assignment was used in PSS. Relative stick directions were recomputed with the camera each poll. B and Z were single presses followed by center. The air search stops at the first non-airborne action, leaving the course, falling below Y −4050 or completing 49 polls. Earlier steering or a different collision before the drop remains open. These are finite tests, with no global claim about nim’s T11.

## Reproduce locally

From the workspace root run [highLipLand.py](highLipLand.py) with the project Wafel interpreter and arguments `build/pss-tyler/into1044/fast44.m64 screen` and then `build/pss-tyler/into1044/fast44.m64 quarters`. Use the same JP geometry and compiled [landing screen](land-drop1191.cpp) as in [the earlier study](land-drop1191.md). From `build/pss-tyler/corner-study` run

```sh
OMP_NUM_THREADS=2 ../land-drop1191/screen 4 < ../highLipLand/sources > ../highLipLand/hits4
```

Run the Python script again from the root with the same movie and modes `jp` and `fast`. This uses the local 1509 drop list and input archives referenced by [screen3668.cjs](../../docs/screen3668.cjs). Results and replay details stay in `build/pss-tyler/highLipLand` outside the proof repository.

# Turning back from the right arch

**Follow-up.** With [steering relative to the slide direction](right-ground.md), the grounded B exit on 2103 actually does return to the road at +92.592 past 894. The earlier 740 exit crosses at +99.682. [Turning before charging](right-entry.md) gives a separate airborne crossing. The [first-step and slower-flight checks](right-window.md) address the other air launches. The comparisons below used the earlier steering choices.

**Mario can turn west at +252.013, but he does it beyond the road.** The [two controller charges](right-inside.md) reached X 2251, Z −1644 on 1541. The new fast launch at +273.701141 beats the left post’s +273.629425 by just 0.072. It sends Mario away from the [road-side guardrail bypass](carry544.md).

These are JP controller replays from the ordinary window warp after castle setup, following Kieran’s opening. No fresh A press or in-course state assignment is used. All counts below are **per A history**. Inherited A and A up throughout gave the same airborne launch records.

## Can a different B stick turn him?

The [release search](right_release.py) tried B with every raw stick pair at the end of each braking history. The two rows come from different walks. The faster walk ends its hold on 2102. The longer one holds until 2111.

| B poll | Grounded slides | Airborne slides | Airborne speed | Airborne facing |
| --- | ---: | ---: | --- | --- |
| 2103 | 26,625 | 38,911 | +262.158905 to +273.701141 | +24069 to +25090 |
| 2112 | 26,876 | 38,660 | +262.112762 to +273.585052 | +24069 to +25091 |

All 77,571 airborne results per A history face east and downhill. B with (7, 127) attains the maximum airborne speed in each row. On 2103 the faster line launches at (2302.975, −1828.662, −1694.735) with yaw +24602. The proposed [straight line](charge544.md) from the post needed yaw −24576 through −24561. The [post geometry](right-shape.md) explains the opposite sign. The eastward motion keeps Mario pressed against the inner face of the right post. A westward step from the road cannot reach its outer face to get the opposite push.

On the longer history we also tried 65 B sticks on each poll from 534 through 2112. Among 102,635 trials there were 100,458 grounded and 2,177 airborne slides. Of those airborne slides, 1,071 launched on 997–1108 at +130.666 to +143.157 and 1,106 on 2037–2112 at +259.992 to +273.585. These samples overlap with the last exhaustive row.

## What happens during the turn?

Here is the **longer** history, B at (7, 127) on 2112, then aim a quarter turn to the positive side of facing on every update. The script compensates for camera motion. X increases eastward. Negative Z is downhill.

| Updates after launch | X | Z | Speed | What happened |
| ---: | ---: | ---: | ---: | --- |
| 1 | 2481.520 | −1894.241 | +272.240 | Outside the road |
| 15 | 3785.255 | −5248.017 | +253.358 | Still going east |
| 16 | 3784.868 | −5500.029 | +252.013 | First movement west |
| 28 | 2919.850 | −8184.740 | +235.838 | Backward air knockback at the course boundary |
| 30 | 2937.668 | −8158.162 | −16 | Speed lost |

* On 2112 the 65 sticks plus (7, 127) gave 23 air launches and 43 grounded starts. We tried 17 steering offsets from each, watching up to 65 updates or until falling below Y −4500 or leaving the level. All 391 air continuations ended in backward air knockback. Three received an extra push from 1676 on the first update. The 731 grounded continuations had at most +100.730 on the next update.
* Earlier on 1102, five of 65 sticks gave air. All 85 air continuations touched a wall. Twenty-one did get west of X 2276 above Y −4500. None reached the road-side checkpoint past 894. For example B with (120, 0) and the same quarter-turn steering gives knockback on the very next update and −16 by update eight.
* We tried 30 standard action sequences on each of 2104–2112 of the longer history. On 2112 the first actions split into 22 freefalls, five airborne slides and three grounded slides. In the prior eight comparisons, braking replaced those 22 freefalls.
* On the faster history we also continued from B (7, 127), B (10, 64) and uninterrupted braking on 2103. Each exit got 160 alternatives on 2104, followed by the same quarter-turn steering after the chosen sequence for up to 48 updates. All 160 airborne slides eventually went west with at least +118. None got back below X 2276 at that speed. All 160 grounded trials stayed grounded on the next update and lost speed. From freefall the next action was freefall 78 times, dive 73 times and ground pound nine times. None returned to the bypass or got the box star.

## What Rocq rules out

[RightArch.v](../../proofs/RightArch.v) checks all 1,126 static triangles in each generated JP and US mesh. Every point above Y −8191 and at or below Y −1400 has X ≤ 2378 and X − Z ≤ 8095. The latter coordinate grows when Mario goes east or downhill.

Start the projection after B at X ≥ 2298, Z ≤ −1618, speed +255 through +274 and facing +24000 through +25100. Both exhaustive airborne sets satisfy those starting inequalities. Use the ordinary [airborne slide steering rule](../../proofs/RorySteering.v), allowing a different analog input every update. At each point from the end of the first update through the end of update 30, including intermediate quarter-steps, at least one of the following holds for every such mesh point.

* Mario’s projected X is at least 70 beyond that point’s X.
* His projected X − Z is at least 115 beyond that point’s X − Z.

The early part of the proof uses the first inequality. By update 19 the second already holds, even if Mario has started heading west. The proof checks the sine and cosine tables and the speed loss bound, then covers the intervals between consecutive updates. The audit checked `right_arch_checked` and `pss_speed_boundary`, with 89 of 89 modules connected.

**Scope.** Ordinary projected travel misses that part of the mesh even if corrections toward a point are below 70 on X and below 115 on X − Z, including rounding, pushes and any contact offset. This does not bound arbitrary collisions, cover the first update before its endpoint, or prove the program always follows this motion. Earlier slower releases, grounded slides, action changes and later flight have separate evidence. The two replay starts are reachable. No full controller pickup or global impossibility follows.

## Reproduce

From the workspace with the [guide variables](../../docs/guide.md) run the script below. Use `fast` for the full 2103 sweep, `full` for 2112, no mode for the charging history, `flight` or `flight early` for the two flight grids, `menu` for the nine late movement comparisons and `exits` for the three exits from 2103.

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/right_release.py" build/pss-tyler/into1044/fast44.m64 fast
~~~

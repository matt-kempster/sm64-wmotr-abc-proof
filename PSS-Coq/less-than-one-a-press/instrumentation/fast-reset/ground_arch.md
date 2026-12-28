# The right pillar reaches 1510 in grounded butt slide

**Both the early and full right-post charges reach the T11 triangle on the ground.** The closest result matches the prepared touchdown in X and Y. Z differs by only 1/1024 unit. The speed, facing, timing and route history still differ. This is a controller approach to the triangle, not a star pickup.

Start with Kieran’s PSS opening, then use the [faster right-post plan](right-inside.md) up to the B poll. Use B with (10,64) at 740 or 2103. Follow the [grounded road crossing](right-ground.md) through 759 or 2123 respectively. From there steer using the stored slide direction and current camera. The [replay](ground_arch_tune.py) embeds the full steering lists and late raw inputs. No in-course state edits are needed.

| B | Arrival poll | X | Z | Speed | Facing | Stored slide yaw |
|---:|---:|---:|---:|---:|---:|---:|
| 740 | 808 | 993.022461 | −5614.064941 | −72.905685 | +22378 | −14216 |
| 2103 | 2175 | 993.000122 | −5614.001465 | +65.945709 | −26552 | −14225 |
| 740 | 786 | 1273.668213 | −5445.305664 | +102.059700 | −28919 | −28919 |
| 2103 | 2150 | 1285.938477 | −5405.083008 | +102.059700 | −28893 | −28893 |

On 808 the slide velocity is (−71.337,+15.044). The negative displayed speed reflects the difference between facing and travel. On 2175 Mario has already spent multiple updates sliding on the ground. The prepared [double relaunch](../../docs/relaunch.md) gets a fresh grounded update at +307.640472. The difference matters because the ground routine limits the stored velocity after the first movement. The full post charge reads +272.731 on 2103 and +96.641 on 2104. The speed gained by waiting cannot simply be carried for 72 grounded movements.

The [JP controller search](ground_arch.py) uses a constant-angle grid, then two steering phases, then local edits aimed at distance, speed, heading and combinations of these. The early run tested 13,358 distinct requested schedules after crossing. 9,203 reached 1510 while remaining in grounded butt slide. The full run tested 13,828 schedules with 9,521 arrivals. Inputs can coincide after rounding or after a candidate has already reached the floor. The fastest observed result on 1510 in both runs was +102.059700. This is a measured peak. A further 21,893 unique raw-stick triples at polls 2173–2175 refined the full charge. The closest triple was (−59,−65), (−69,−69), (−108,−49).

From the workspace root, run just the first invocation below for the four embedded replays with both A histories. The other invocations repeat the searches.

~~~powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$m = 'build/pss-tyler/into1044/fast44.m64'
& $jp -B "$f/ground_arch_tune.py" $m
& $jp -B "$f/ground_arch.py" $m 740 14000
& $jp -B "$f/ground_arch.py" $m 2103 15000
& $jp -B "$f/ground_arch_tune.py" $m 25000
~~~

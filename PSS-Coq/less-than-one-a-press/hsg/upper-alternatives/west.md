# Joining the sequence at wall 1044 from the lower rail

**Mario can reach the right point on 1044 and keep first-person deceleration. The return tested here leaves him moving too slowly and in the wrong direction.** One zero-A line reflects off 1044, 1186 and 1041, then goes to 1188. The closest inherited-A reflection is within 0.003 units of the working point. Supplying just speed and facing there gives the entire finish in Wafel JP. The controller-only version leaves the box intact.

nim identified T11. Kieran developed the speed-buildup and T11 reference recordings. These tests use the same normal PSS spawn and lower charging rail as [the earlier return study](../README.md).

## Three actual wall-1044 contacts

The [eight-reflection reference](../pre-1186/geometry.md) leaves 1044 at (1480.073, −2142.602, −4360.923), signed speed −345.845 and yaw −11826. The following rows are separate controller runs. Velocities are the X and Z components just after the reflection.

| Route | A state | Sample | Signed speed | Facing yaw | Velocity X, Z | Next result |
| --- | --- | ---: | ---: | ---: | --- | --- |
| triple | Released | 2140 | −251.925 | −14663 | +248.539, −41.164 | 1186 on 2144, 1041 on 2148, 1188 on 2152 |
| fast | Released | 2090 | +302.927 | 12742 | +284.588, +103.801 | 1185 on 2093 |
| contact | Inherited | 2156 | −212.426 | −17064 | +211.964, +14.002 | Last wall on 2160 is 1185 |

The last row reaches (1480.073242, −2142.602295, −4360.919922). The outgoing Z velocity is positive. The working path travels toward negative Z. Neither the action nor the camera mode needs to be supplied at this point.

**Testing the missing motion.** I supplied −345.845001220703125 and yaw −11826 once immediately after the last row. Neutral input with A still held produced 1186 on 2159, 1041 on 2162, 1189 on 2165 and the two T11 contacts on 2168. Mario landed at +333.124 on 2169 with the finish inputs, broke the box on 2225, saw its child star on 2234 and collected the same child on 2340. The verifier checks the parent and used-object identities. Repeating the inputs with no change left the box intact. Changing just speed or just yaw also missed T11 within the 13-update diagnostic interval. No run pressed A in PSS.

## One update before 1044

The working approach has +346.845001 and yaw −19742 at (1571.85278, −2126.06348, −4239.05273). The inherited-A run named **before** reaches (1588.89722, −2126.02441, −4239.79590) on 2083. This is 17.061 units away, with speed +311.41333 and yaw −4196. The A-released counterpart, **released**, reaches nearly the same position at +311.41254 on 2082. Both are traveling uphill toward +Z.

- With the original motion each contacts 1048 next. With only the target speed supplied each also contacts 1048.
- With only yaw −19742 supplied each reflects on 1044, 1186, 1041 and 1189 on updates 1, 4, 7 and 10. On update 13 each hits 1037 instead of entering T11.
- With the target speed and yaw supplied once, the same four reflections give the T11 pair on update 13. Stick (124, −11) lands Mario on update 14. These short controls end at the landing.

The [yaw sweep](west-sweep.py) tested all 65,536 initial facing yaws at the inherited run’s reached speed with neutral steering thereafter. Each row retains only trials passing all previous rows. A reflection requires the intended last wall and the expected speed sign.

| Update | Requirement | Yaws remaining |
| ---: | --- | ---: |
| 1 | 1044 | 8,626 |
| 4 | 1186 | 2,480 |
| 7 | 1041 | 1,201 |
| 10 | 1189 | 913 |
| 13 | 903 then 1034 in one resolution, entering freefall | 0 |

The 913 yaws run from −20032 through −19120 inclusive. This is a timing-specific result for one position, speed and action. Other launch points, later steering and other timing remain open.

## Search scope and the distance problem

A targeted search varied the flight after the lower rail, finish-room controls and C-up timing using earlier controller routes as seeds. For each A condition, 7,500 proposals were filtered for the decelerating action at speed magnitude at least 283. States were deduplicated by position, signed speed and facing. Each retained state received at most 144 neutral updates with the same A state. The search watched the upper road for successive sign-changing reflections with the desired final wall in the movement log. Individual runs may have other earlier reflections. Counts are per retained starting state, with no fixed time gap between reflections.

| A state | Retained | 1044 | Then 1186 | Then 1041 | Then 1189 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Released | 4,091 | 1,024 | 665 | 174 | 0 |
| Inherited | 4,169 | 1,369 | 831 | 0 | 0 |

No paired T11 push was observed in these controller searches. The selected trials below are reproducible. The exploratory counts describe the search performed locally and do not bound other inputs.

The [distance check](west-budget.py) uses the [four road sections](../pre-1186/budget.md). Reaching the nominal point before 1044 from the chute mouth requires at least 14,998.768 horizontal units through those sections. With uninterrupted one-unit deceleration, no extra net travel from wall pushes and even counting the entire crossing update, arriving at +346.845 takes at least 41 updates. That requires **386.845 at the mouth** or **371.845 at the first bend**. The inherited run’s slightly different point has the same thresholds. Kieran’s recorded mouth crossing has 377.082 speed. At or above 346.845 that gives 31 updates and at most 11,224.557 nominal units, short by about 3,774. This is why steering the ordinary return alone is an unlikely way to join at full speed. Skipping road sections, gaining speed or changing the action would require a new check.

## Reproduction

[Controller runs](west-inputs.csv) · [JP observations](west-jp.csv) · [JP replay](west-replay.py)

Use the workspace Wafel JP Python with `west-replay.py` and two local movie arguments in order, `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64` and `build/pss-tyler/hsg/private-cases/held-adaptive.m64`. The script verifies hashes through 1,987 or 1,988 records respectively. The normal-entry helper places Mario outside the castle window before warping and replaces the first 34 samples. All later inputs through the reached state are controller-only. The CSV records zero-based input indices, counts, buttons including inherited A, and raw X/Y. The observations use the number of completed inputs. For `west-sweep.py`, pass only the inherited movie. The [budget checker](west-budget.py) reads the local decomp mesh without a movie.

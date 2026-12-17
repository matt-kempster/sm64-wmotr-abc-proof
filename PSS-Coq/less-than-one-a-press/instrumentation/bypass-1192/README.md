# From wall 1192 to nim’s T11 corner

[The 1194 → 1038 → 1189 shortcut](shortcut1194.md) is reachable via 1000 or 1054. The [controller inputs](../fast-reset/into-1194.md) reproduce the three turns. [Two supplied heading changes](early1194.md) produce 160 pickups. Rocq checks the heading and displacement conflict on the unsteered return. A [different approach through 1041](alternate1194.md) gets the right heading, but a rail drop interrupts the tested arrival before 1044.

[New road-side returns](road-west.md) turn west on 1189. At the two actual controller positions, supplying just speed and yaw gives inherited-A pickups. Both still need about 15 more speed and 45° of steering. The [Rocq results](../../docs/rail-1177.md) give three ground exclusions and check the residual double-contact heights.

[Skipping the 1191 turn](positive-join.md) gives two other ways to finish with inherited A after supplying a single field. The controller has enough speed after 1184 but faces east. A return through 1189 has the right heading but needs another 64.400 speed in the tested example. A reverse calculation and JP rail crossings explain why uninterrupted grounded approaches to three narrow targets fail.

[Two updates after 1191](late-aim.md), a single prepared X, Z, speed and yaw change gives a JP box-star pickup with inherited A via 903 → 1038. The [controller trials](late-controls.md), [later westward turns](late-branches.md) and [wall-angle tests](late-planes.md) leave the connection open.

[Changing the approach before 1192](downhill.md) moves the fast crossing about 0.10 downhill. It remains 312.245 units uphill of the T11 corner. On the [angled route](angled-downhill.md), 1191 brings Mario closer but leaves only 151.058 westward speed. [Rocq checks](limit-downhill.md#what-rocq-now-establishes) the direct step at both headings and the additional displacement needed with other headings.

[Later inputs and turn geometry](late-west.md) test the direction after 1192. Another [controller return](../near-charge/approach.md) turns west on 1190 after 1038, too far uphill.

**Mario can bypass 1041 from floor 982 with no new A press.** He can reach a usable point one update before nim’s T11 launch without touching 1189 either. The controller route falls through the gap east of the overlap. The successful launch and pickup from that point still require a one-time change to speed and facing in the JP model. The 0× and 0.5× box-star question remains open.

nim identified the T11 spot. Kieran developed the T11 and high-speed reference movies. The released-A routes use the first 482 inputs of Kieran’s high-speed opening, then the [floor 982 route](../east-charge/README.md) to −401.120728 on sample 3584. Mario enters through the castle window after the usual test placement outside the level. The held-A replay starts with A already down before the warp and uses aligned sample numbers.

## The direct route

On `corner`, Mario reflects from 1035 on 3697 and 1192 on 3701. On 3705 he slides along walls 1038 and 1037 without reversing and ends on floor 1510 at **(995.246033, −2368.881104, −5615.865234)**. There are two quite different ways off that floor.

| Measurement | Controller only | Supplied motion once at 3705 |
| --- | ---: | ---: |
| Signed speed and facing at 3705 | −270.073517, 28940 | +317.468719, −14288 |
| Next X and Z velocity | −96.838, +251.044 | −310.100, +63.168 |
| First quarter, X and Z before pushes | 971.436, −5554.139 | 918.999, −5600.333 |
| Wall pushes in that quarter | None | 903 then 1034 |
| Result on 3706 | Freefall east of the overlap | T11 launch at +316.469 |
| Following inputs | Tap Z on 3707, land on 1023 at zero on 3722 | Land on 1033 on 3708, break the box on 3765, see its child on 3774 and collect it on 3880 |

The two assisted pushes are consecutive in the same quarter. The second starts exactly where the first ends. Mario ends the quarter at X = 919.072, Z = −5597.628. The hit test uses the **pre-push** point, which explains why the final X can exceed 919. Supplying −317.468719 at yaw 18480 produces the same launch velocity. With sticks (−28, 100) and (−37, 97) this negative variant also lands on 1033. Only the positive variant here has a verified pickup.

Changing just the signed speed or just the facing misses the intended launch. For a sign-independent check, I tried all 65,536 facings from the actual 3705 position at −270.073517 with one neutral update. **9,584 fell and none had the pair.** Keeping the original motion and playing the positive finish inputs instead of tapping Z takes Mario below Y = −4700 by 3747 with the box intact.

### How much speed is missing at this point?

The [ground step](../../../../../reference-sm64-decomp/src/game/mario_step.c) multiplies each horizontal velocity component by the floor normal’s Y component divided by four. On 1510 that factor is 0.245879174. After one unit of deceleration the controller can move at most **66.160** horizontally before wall corrections. Even X alone needs 76.246 west to get within the projection of 903.

For a direct upper query with no preceding displacement, the closest point satisfying X ≤ 919 and the radius-50 plane condition on 903 is approximately (919, −5600.552). It is 77.769 units away. That gives a starting magnitude of at least **317.288** in real-coordinate arithmetic, about **47.215** above what the controller has. The working example uses 317.469. Even the right speed needs a much more westward heading, about 57.5° from the actual motion. This is a local estimate for this point and this quarter. Earlier takeoffs, other floors and additional pushes can change the requirement.

## Other controller routes

The table gives selected reflections before the target. In the three 1189 rows, bypass means that the return from 982 has no 1041 push through the 1189 exit. Some later neutral continuations touch 1041. All four freefalls below avoid both 1041 and 1189 through launch.

| Route | Selected reflections | At 1192 | Result |
| --- | --- | ---: | --- |
| `corner` | 1035 → 1192 | −274.074 | Freefall 3706, quarter 1, −269.074 |
| `gap` | 1035 → 1192 | −274.873 | Freefall 3704, quarter 4, −270.873 |
| `bank` | 1192 → 1038 → 1191 | −287.100 | Freefall 3712, quarter 1, −274.100 |
| `rapid` | 1192 → 1038 → 1191 | −290.818 | Freefall 3708, quarter 1, **−279.818** |
| `short` | 1192 → 1037 → 1189 | −289.392 | 3707 at −280.392, yaw 25203 |
| `positive` | 1192 → 1038 → 1191 → 1042 → 1189 | +301.954 | 3698 at **+287.954**, yaw −7845 |
| `bypass` | 1192 → 1038 → 1191 → 1037 → 1189 | −274.620 | 3716 at −258.620, yaw 23760 |

**Can the freefall save speed?** Each of the four falls has a death-plane floor reference at Y = −8191. With neutral input all four fall below Y = −4700 after 41 more updates. An immediate one-poll Z press lands Mario on **1023** sixteen updates after the fall. The ground pound erases all forward speed. By 3755 the four runs have returned to the road at +24.72 to +30.29. At the first air poll on `gap` and `bank`, every raw stick with only inherited A left Mario in freefall against 900. Every raw stick adding B gave backward air knockback against 900. These 262,144 trials cover one poll per start and button choice. Later steering and other button sequences remain open.

**How close is the 1189 exit?** On `bypass`, X = 1891.911011 and Z = −5814.740723, only **0.02841** horizontally from the [prepared upper-road departure](../incoming-1189/README.md). Mario’s velocity is (−196.605, +168.021). He reaches 1042 four updates later. Supplying +313.2113 and yaw −14096 once at that reached position sends him through 903 and 1034 on 3720. In JP with inherited A he lands on 3722, breaks the box on 3780, sees its child on 3789 and collects it on 3892. The unchanged run with the same finish inputs ends on the finish-room floor with the box intact.

## Why the faster return missed

The three faster comparison routes follow the [1008/1009 rail](../feed-1041/README.md). They exit 1192 at yaw 31702. `high` has −318.163, `fast` has −317.189 and `edge` has −315.994. They spend almost all their speed moving toward positive Z. On `high` only 32.642 goes west. All three reflect from 1037, then 1188 and 1041.

On `edge`, the second quarter of 3675 reaches **X = 918.998840**, almost exactly the successful X. But Z = −5631.795 is still 31.24 units short of the plane band. The lower query pushes on 1038. By the upper query Mario is at X = 940.010, Z = −5670.277. Changing the facing at the `fast` 1192 exit also failed. Among 65,536 supplied headings with neutral input for up to eleven updates, 60,410 stayed in deceleration, 5,062 reached 1041 first and 64 fell. Sixteen falls were near the corner. None gave a T11 launch.

The [geometry calculation](geometry.py) explains two obstacles under restricted assumptions.

- A radius-50 upper push on the inner plane of 1034 or 1038 leaves Mario about 50 units on the road side. The overlap requires signed distance below −47.25. An 80-unit quarter at speed 320 cannot cover that separation unaided.
- Coming around the east end from X ≥ 993 needs at least 74 units west, hence at least 296 west speed. A straight trip from an isolated radius-50 push on 1192 to the overlap at magnitude ≤ 320 allows at most 281.74 west speed. Even allowing displacements by 1034, 1038, 1037 and 1042 alone, X + 2Z must increase by at least 73. Those pushes decrease it. A fixed heading with west speed ≥ 292 throughout at magnitude ≤ 320 also decreases it.

These checks use the real-coordinate mesh and restricted paths. They leave other wall combinations, changes of direction, heights and speeds open. **The next useful search is a late turn toward negative X near the east end of 1038.** Score the last quarter by its unpushed X and Z and the clearance of the lower query. The two near-identical X readings above show why optimizing X or total speed alone misses the launch.

## Replay and evidence

The local US movies and matching starting states are in `build/pss-tyler/via1192` under the workspace root. Use `corner.m64` and `corner.st` for the direct attempt with the Z recovery. All ten movies have 3,755 samples matching the shared prefix, listed controls and neutral padding. They use the same starting state and contain no A-down inputs. In the US traces the box stayed intact and no child appeared throughout samples 35–3755.

I tested whether a single button tap could change the approach while Mario was decelerating in first person. With A inherited and the stick neutral, I tried B, Z, C-down, C-left or C-right on each poll from two polls after C-up through the route’s target inclusive. For the fast routes this ends at the first encounter with 1038, for the four falls at departure, and for the other three routes at 1189. Across **751 timings per button** on the ten routes, [all 3,755 trials](taps.py) preserved the controller action, position, velocity, signed speed and facing through the target. This leaves open earlier changes to the stick or C-up timing, button combinations and longer holds.

The [guide](../../docs/guide.md) gives commands. [Inputs](inputs.csv) branch at 3585. Use neutral input after each listed sequence, keeping A in its original state. [Observations](observations.csv) record selected updates. [Finishes](finishes.csv) start one update after the assisted pair. The [verifier](verify.py) checks the box’s own child by parent pointer and verifies that Mario uses that same object. It records both positive assisted pickups separately from controller play.

All ten controller routes replayed in Wafel JP with A released and continuously held. The released-A stock US movies matched the JP action, position, velocity, signed speed and facing for samples 35–3755, **37,210 comparisons** including repeated prefixes. US comparisons cover controller play only. The wall events, assisted finishes and finite sweeps are JP observations. No controller run produced the pair or broke the box through 3755. These are replay results and conditional calculations outside the Coq proof.

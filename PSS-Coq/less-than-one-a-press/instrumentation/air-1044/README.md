# Airborne transitions before 1044

**No controller pickup found.** The rail-888 departure carries Mario over the wall. A dive at the right time gets the correct facing with too little speed. Landing on the road early enough to reach the wall causes a slide instead of the required deceleration. A separate controller approach reaches the rail at nim’s T11 by ground pound but stops there. These are JP replays and conditional geometry checks outside Rocq. Other inputs and routes remain open.

nim identified T11. Kieran made the T11 and high-speed recordings. Controller trials begin with the castle window approach prepared, the normal slide spawn and the [floor 982 charge](../east-charge/README.md) through sample 3584. A starts up or held from before the warp. Every controller replay checks that no new A press occurs.

## What can be reached by controller

[Actions and inputs](actions.py) and [observations](actions.csv) give ten routes, including these three variants of the [earlier returns](../bend-1802/README.md). A turn here means a sign reversal on the last listed pushing wall.

| Route | At 1044 | Following turns |
| --- | --- | --- |
| return | Sample 3714, −274.883850, yaw −15939 | 1186 at 3717, back to 1044 at 3720 |
| chain | Sample 3744, −242.072205, yaw −13941 | 1186 at 3748, 1041 at 3752, 1188 at 3756 |
| closer | Sample 3790, −197.015594, yaw −13582 | 1186 at 3794, 1041 at 3799, 1188 at 3804 |

For comparison the intended 1044 exit has **−322.211304 and yaw −11646**, with 1186, 1041 and 1189 three updates apart. On `chain`, change the `east` stick at 3603 to (−109, 92). Its first two turns after 1044 are each four updates apart.

The C-up choice before deceleration sets the first-person input flag. In the slide camera, `act_decelerating` skips its other action choices while the flag stays set. At ten turns or near misses, try every subset of B, Z, L, R and the four C buttons starting on any of the last four inputs through the turn, with centered or alternating corner sticks. Test A up, inherited A, and releasing inherited A when the change begins. All **61,440 holds** preserve action, position, velocity, signed speed, facing, floor, pushes and first-person input. Camera yaw is allowed to vary. This leaves more general input histories open.

Changing the earlier C-up choice does affect the action. Omitting it or replacing it with Z, B or B+Z on the same stick gave less than 260 speed magnitude 15 updates later on all ten paths and both A histories. For example, B on `east` gives a jump kick, freefall landing, then butt slide. Its speed magnitude is below 100 five updates after B.

[starts.py](starts.py) makes 6,500 seeded stick variations for each of 18 controller prefixes. It keeps 40,854 distinct deceleration samples with magnitude at least 330, grouped on XYZ, speed, facing and floor. [screen.cpp](screen.cpp) follows those samples to the first exit from the [static deceleration model](../late-1042/search/README.md) or sample 3795. Of 7,357 starts turning on 1044 or coplanar 1049, there are 1,610 turns with decreasing Z. Of those, 1,504 leave with negative speed, 541 continue to 1186, 228 to 1041 and zero to 1189 as consecutive turns within the horizon. No sampled quarter starts on 888, 889, 1180, 1181 or 1043. No paired 903/1034 launch appears. The filter does not simulate airborne continuations, dynamic objects or general action transitions. The three table entries were replayed separately in JP.

## Reaching T11’s rail from 982

[Two controller returns](return.py) change the [fast42 inputs](../into-1042/inputs.csv). Change only the following sticks, keeping C-up at 3626. Center after 3627.

| Return | 3602 | 3603 | 3626 | First freefall |
| --- | --- | --- | --- | --- |
| rail | (−15, −96) | (−29, −120) | (−32, −67) | After 1185 → 1048 → 881 at sample 3711 |
| corner | (71, −72) | (35, 21) | (−24, −73) | After 1190 → 1037 → 1190 at sample 3714 |

The first reaches (2325.824, −1940.011, −2760.491) at +277.884. Mario moves east, away from the required part of 888. The second leaves the road near T11 at **(935.075684, −2368.621338, −5588.268066), +272.602600, yaw −12116**. Its prior position on 1510 is (1058.125, −2364.392, −5641.462). The pair did not occur.

The two A histories match across 513 post-charge observations each including 32-update continuations. With A held, all 65,536 raw sticks were tried with no other button, B, Z or B+Z on the first airborne input of each route. All 524,288 tests end that input over 1653.

| Buttons | rail | corner |
| --- | --- | --- |
| None | 882 once | 903 alone, X = 660.779–670.500, speed 269.753–272.753 |
| B or B+Z | 882 four times | 903 alone, X = 850.054–861.138, speed 45.15–48.15 |
| Z | Ground pound, zero horizontal speed | Ground pound, zero horizontal speed |

**Tap Z at 3715** on `corner` and center the stick. Mario rises during the ground-pound startup and lands on **1033** at 3730 with Y = −2272.166992. This reaches the rail without the T11 pair. [carry.py](carry.py) follows 293 steering plans from this landing and the same 293 plans from the freefall without Z. It uses the [1023 study’s directions](../rail-1023/verify.py), then neutral input, through 260 movements or Y below −6500. No tested continuation breaks the target box.

After Z, Mario starts a butt slide. All 293 paths leave the four local rail floors or the slide action within 27 updates. The greatest sampled speed magnitude at exit is 52.84134. Without Z, none of those plans puts Mario on the four floors in a grounded action. Some get back to the finish room. The closest sampled point to the box center is 681.776 units away, at rest on floor 1786.

## What happens if Mario reaches the prepared rail drop

[rail.py](rail.py) isolates the quarter off 888 identified by the [reverse check](../bend-1802/README.md#what-prevents-a-grounded-arrival). It starts a movement at the mid-update rail point with one extra unit of speed so the first quarter matches. This supplies the departure. Controller access to it remains open.

The example leaves the ground at X = 2256.947, Y = −1986.314, Z = −3993.265, speed +325.211304, yaw −19922 and zero vertical speed. The following two outcomes hold for all **1,782 prepared rail points**, both with A up and inherited.

- **Freefall.** At air update three on neutral the example has X = 1344.976 and Y = −1998.314, already west of 1044. The low air query is at Y = −1968.314, above even the −1996 top of the wall. By update four Mario is over 1653.
- **Delayed dive.** Steer sideways twice, press B on air update three, then steer forward. The seven raw inputs are in `BOUNCE`. Mario hits 1044 on update seven at the desired yaw **−11646**. The example ends at (1482.860, −2070.314, −4312.254) in backward air knockback at **−48.750**. Speed becomes −16 on update eight. After landing it reaches at most 23.090 magnitude through update 20. No pair.

The script also compares 4,608 single-input and 162 timed branches per A history on the example, including the opposite speed sign and facing. Its static bound covers four airborne updates from this narrow departure with unchanged heading, zero starting vertical speed, gravity −4, sideways speed up to 10, change in speed magnitude from −3.86 through +0.16 per update, and a possible 15-unit reduction on a backwards dive. Under its stated projection, rounding and static collision assumptions, no wall is in range and the path stays above the projected floors. X is between 1014.83 and 1137.32 after four moves. The bound excludes other sources of displacement, positive-speed dives, ground pounds and altered starting falls.

## Can an earlier fall land in time?

**Changing fall speed.** The optional `--descent` comparison supplies vertical velocities from 0 to −75 in integer steps after the example drop, both horizontal signs with corresponding yaw, B on the first air input or no B, and nine fixed sticks. Among 2,736 trials, 1,420 touch 1044/1049 within eight updates, including 195 that land on a contact quarter. Of the 1,420, 476 later touch 1186 within 18 updates of departure. None has horizontal velocity magnitude at least 300 there on that first later contact. None reaches the T11 pair by 18.

Two updates after first contact, 152 trials show positive X velocity and a forward-speed field of at least 300 in magnitude. **None has 300 actual horizontal speed moving east** at contact or on either of the next two updates. At initial vertical speed −47, normal sign and neutral stick, Mario lands against 1049 on update three at +321.161. On update four the forward field still reads +315.197 while the velocity components (+80.698, −39.847) have magnitude 90. On update five the field reads −88.770.

**Matching the desired position.** [landing.py](landing.py) supplies freefall one airborne quarter before three exact ground points, three through one movements before the wall. The ordinary grounded control reaches the pair. The matched freefall landing goes through `common_landing_cancels` in `src/game/mario_actions_moving.c`. Sliding takes priority over first-person handling on this slope. The slide stores at most about 100 speed before a slippery wall reflection multiplies it by 0.9.

| Landing X | Maximum forward-speed field on the first move | Maximum stored slide magnitude |
| ---: | ---: | ---: |
| 2104.846191 | 325.680115 | 100.000015 |
| 1802 | 324.680115 | 100.000014 |
| 1500.087891 | 323.680115 | 90.000019 |

Each maximum is over all 65,536 first sticks after that prepared positive freefall landing with A held and no other button. Each sample enters butt slide. At X = 1802, neutral gives actual stored speed 100 then 88.622 after the wall. At X = 1500.088 every stick hits 1044. Separate tests of reversed motion sign and facing, dive, and combinations of B, Z and C-up also lose the needed motion. The three landing checks fix the prior camera history, slide yaw and vertical speed. They give no universal limit on all approaches.

**[Follow-up on 1190](../air-1190/README.md).** Two controller approaches bracket the contact cutoff. Just outside, Mario overshoots the rail. Just inside, 1038 keeps him grounded. A different controller position supports a T11 launch at sample 3700 and a fast landing on 1033 when supplied speed and facing. The [direct ground minimum](../../docs/t11-facing.md) still applies under its own 1510 conditions. The missing step is reaching the working motion.

## Reproduction

From the workspace root use the [guide variables](../../docs/guide.md) and the [local surface dump](../late-1042/search/README.md). Keep the movie, game data, generated starts and binaries local.

```powershell
$study = "$pss/instrumentation/air-1044"
$out = "build/pss-tyler/corner-study"
& $python -B "$study/actions.py" $movie --sweep
& $python -B "$study/rail.py" $movie
& $python -B "$study/rail.py" $movie --descent
& $python -B "$study/landing.py" $movie --sticks
& $python -B "$study/return.py" $movie --sweep
& $python -B "$study/carry.py" $movie
& $python -B "$study/starts.py" $movie "$out/air-starts"
```

Compile and run the static filter with Ubuntu-24.04 from the workspace root.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/air-1044
out=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$study/screen.cpp" -o "$out/air-screen"
(cd "$out" && ./air-screen < air-starts > air-events)
```

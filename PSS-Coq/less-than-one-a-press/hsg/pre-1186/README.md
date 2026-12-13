# Can a normal PSS entry feed wall 1186?

From the ordinary slide spawn, Mario can hit 1186 and then 1041 with A released. The next bounce on that run is **1188**. A different run with A already held reaches within **0.06574** units of the desired pre-bounce position. Supplying the requested speed and facing once there produces 1186 → 1041 → 1189 → both T11 rails → landing → box break → collection of the box’s star. A continuous controller-only route remains open.

nim identified the T11 overlap. Kieran developed the T11 and speed-buildup recordings. The target for this test was derived by tracing the successful approach backward from 1189.

## What the controller can reach

The target one update before 1186 is (2050, −2173.18115, −4647.66943) with signed speed −343.845001 and facing yaw −11826. Its velocity is (+311.728, −145.103) in X/Z. All three inputs below start at the normal PSS spawn. Distances are 3D and samples count controller polls in each individual movie.

| Run | Pre-bounce sample | Distance | Speed | Facing yaw | X/Z velocity | Result |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| A released, faster approach | 2097 | 14.52 | −294.923 | −22982 | (+237.690, +174.593) | 1186 at 2098, heading toward +Z |
| A released, two reflections | 2143 | 223.18 | −248.925 | −14663 | (+245.580, −40.674) | 1186 at 2144, 1041 at 2148, 1188 at 2152 |
| A already held | 2114 | 0.06574 | −260.024 | −21971 | (+223.439, +132.994) | 1186 at 2115, 1048 at 2119 |

The two-reflection run changes direction after repeated bounces between 1186 and 1044. Its final 1186 update also touches 1187, and the 1041 update also touches 1045. The fourth upper wall query ends on 1186 and 1041 respectively. The next reflection occurs at Z = −5424.00, about 408 units short of the reference reflection at Z = −5831.69. The sign of Z motion before 1186 is correct, but its magnitude is only 40.67.

First-person deceleration keeps this line hard to steer. At each of the 13 samples 2139–2151, a separate JP test tried 25 sticks crossed with all 16 combinations of B, Z, R and C-up. At each sample the 400 choices gave one immediate result for position, forward speed, facing, action and camera movement flags. The game checks first-person mode before the usual stick, punch and slide branches. [Movement code](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L1072)

## Which change makes the finish work?

In the held-A run, Mario reached (2050.065674, −2173.181152, −4647.672363) by controller input. He was 83.821 speed units short, and his Z velocity had the opposite sign. Supplying only speed kept the 1048 turn. Supplying only yaw gave 1186 at update 1, 1041 at 5 and 1189 at 9. That left +251.024 after 1189. With both values supplied, the corresponding updates are 1, 4 and 7. [Four JP branches](held.md)

With the original −260.024078 speed, I supplied each of the 65,536 possible initial yaws separately, then kept A held and the stick neutral. The first sign-changing bounce had to occur on update 1 on 1186. The next two sign-changing bounces had to include 1041 and 1189 respectively. Of the 16,736 headings that passed the first check, 3,488 passed the second and 2,537 passed the third. All 2,537 hit those walls on updates 1, 5 and 9. **None produced both T11 pushes by update 20.** This checks one reached position and one speed with this continuation.

With the requested speed supplied, I also tested every yaw from −13874 to −9778 inclusive. Three of those 4,097 yaws produced the scheduled three reflections, both rail pushes on update 10 and a landing with stick (104, −56) on update 11. They were −11827, −11826 and −11825. This narrow range applies to the fixed position, speed and inputs.

## Full held-A finish

The US control and conditional run used byte-identical movies and starting states. The inherited A bit was initialized in the castle state before the slide warp. The JP simulation holds A through the ordinary warp from a prepared position outside the castle window. In PSS the control uses only controller input. In the conditional run I supplied forward speed −343.845001220703125 and facing yaw −11826 once at sample 2114. The X and Z velocity columns on that row still show the last movement. The game recomputes the velocity before the first quarter-step on 2115.

| US sample | Result with both values supplied |
| ---: | --- |
| 2115 | Wall 1186 at +342.845 |
| 2118 | Wall 1041 at −339.845 |
| 2120 | Kieran’s incoming X/Z velocity (+228.414536, −248.929794) |
| 2121 | Wall 1189 at +336.845 |
| 2124 | Fourth quarter-step, upper wall check contacts 903 then 1034. Freefall at +333.845 |
| 2125 | Stick (30, −37) lands Mario on the slide for the full finish |
| 2181 | The box begins breaking |
| 2190 | The box’s child star appears |
| 2296 | Mario uses that same child and enters ACT_FALL_AFTER_STAR_GRAB |

The stick (104, −56) used in the short diagnostic also lands Mario. The full finish uses a separately fitted controller sequence after the paired push. The US box child and used object are both 0x803481e8 on pickup. The JP replay independently checks the star’s parent, then checks Mario’s used object against that star. The 120-star save makes the object identity more informative than the counter. The control left the box intact through its last US PSS sample, 2238. Neither variant pressed A in PSS.

## Search scope and next test

An A-released search varied the lower rail release, the finish-room turn and C-up timing. From 65,000 proposals it retained 32,506 distinct decelerating states, keyed by position, signed speed and yaw. It followed up to 130 neutral updates. In the tracked area, 9,031 returns reflected on 1186, 7,671 did so with negative incoming speed, and 201 turned on 1041 next within the search window. A follow-up around those lines tried 15,500 proposals and retained 6,351 distinct starts. It tracked up to 207 updates and found 682 with the first two reflections. Neither search recorded all three in order or the double T11 push. These sets can overlap. The [held-A search](held.md) independently retained 13,893 distinct returns.

The [road length and speed check](budget.md) explains why changing the finish-room turn alone is unlikely to work. Along the measured road sections, uninterrupted one-unit deceleration with no extra net distance from collision pushes requires at least 384.845 speed at the chute mouth. Kieran’s original return has 377.082 there. Its remaining nominal travel while retaining at least 343.845 falls short by 2,911 horizontal units. This argument permits other approaches that skip the measured sections, gain speed or use other actions.

The [eight-reflection test](geometry.md) produces the exact requested speed and yaw at a different position 49.43 units away from the first target. The [upper-rail follow-up](../upper-charge/README.md) reaches the rail from normal entry and builds about 201 speed there. It comes within 0.008 units of the eight-reflection start, but the second ordinary sliding update after the side push already drops the speed below 101. A route into the 1044 reflection with the requisite motion remains open.

## Evidence and verification

[Stock US samples](routes-us.csv) · [US quarter-step contacts](quarters-us.csv) · [Held-A approach](held-inputs.csv) · [Released routes and held-A finish inputs](routes.csv) · [JP replay verifier](replay-routes.py)

The two released branches use the same first 1,987 input records as Kieran’s buildup. The two held branches use the same first 1,988 records of the inherited-A variant, followed by the held approach and the finish labeled “both” in the input table. The verifier checks prefix hashes. Run it with the project’s Wafel JP Python and the two local variants `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64` and `build/pss-tyler/hsg/private-cases/held-adaptive.m64` from the workspace. Add `--exhaustive` for the steering test and the full yaw sweep at the reached speed. The stock US emulator wrapper timed out waiting for shutdown after writing every expected sample. The retained traces passed completeness, A-button and object checks. The JP replay reproduced the selected US movement milestones through the pickup.

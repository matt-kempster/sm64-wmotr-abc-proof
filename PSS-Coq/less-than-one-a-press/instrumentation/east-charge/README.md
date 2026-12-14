# Floor 982 works from normal PSS entry

Mario can build to **−401.120728** on the lower east rail against wall 768. The route works with A released and with A continuously held across the warp. It reaches the finish room and returns uphill. The tested returns miss nim’s T11 overlap. Kieran made the T11 and high-speed recordings. This line keeps the opening of Kieran’s high-speed movie and takes a different route from sample 483 onward.

## How to start the charge

The crucial decision comes before the final crossbeam. Steer left with stick (−27, 127) for 19 polls beginning on 483. Roll out with B and (−15, 127) at 502, then keep the stick there through 514. Mario lands on the beam. With A released, use B and (0, 54) on 515 and brake with (−85, −90) through 533. He falls alongside wall 1050 and grabs the edge of floor 895. The [entry sequence](entry.csv) includes the remaining steering.

The ledge turns Mario to yaw −16323, with the downhill direction at −32768. That difference of 16445 is only 61 angle units beyond a right angle. On the slow climb he comes to rest. His first slide is backward on his stomach. Guide him around the inside of the bends to 981, then 982. In the last few updates, bend the trajectory toward +X and straighten it again just before the front. His X velocity falls from +6.28 on 910 to +0.16 on 916.

This explains the difference from the [butt-slide route](../east-rail/README.md). That route reaches the correct position and facing, but each bounce consumes three airborne updates. In the stomach slide, leaving the edge gives ordinary freefall. One airborne update returns Mario to the rail. The [earlier prepared test](../east-ledge/README.md) also uses a ledge grab. Its setup on the road by 981 is unnecessary here.

| Sample | Event | Signed forward speed |
| ---: | --- | ---: |
| 533 | Ledge grab on 895, A released | +57.841911 |
| 571 | Backward stomach slide starts | −1.222224 |
| 905 | First contact with 982 | −32.998432 |
| 916 | First departure against wall 768 | −42.899296 |
| 917 | First freefall landing on 982 | −42.048725 |
| 3078 | First departure beyond 333 in magnitude | −333.022003 |
| 3174 | First beyond 345.845 | −345.957977 |
| 3286 | First beyond 360.845 | −361.052399 |
| 3583 | Last landing | −400.000214 |
| 3584 | Release after 1,334 returns | **−401.120728** |
| 3603 | Finish-room landing | −384.772064 |
| 3608 | First-person deceleration uphill | −382.672058 |
| 3630 | Road 1404 at Z = −2023.55 | −360.672058 |
| 3637 | Reflection off 1135 | +353.672058 |
| 3678 | One update before 1186, yaw 8508 | +312.672058 |
| 3679 | Reflection off 1186 | −311.672058 |
| 3683 | Contact with 1048 and 1050 | +307.672058 |

These are sufficient entry conditions on one line. The minimum entry speed and the absolute maximum departure from 982 remain open. [Recorded states](observations.csv) give the positions, actions, velocity components, facing and slide yaw. The numbers count completed inputs in the original movie’s numbering. Wafel starts after the normal castle window warp at movie index 34. The inherited-A opening replaces indices 34 through 92 with 60 polls, then resumes at index 93. It also uses Z and (−10, −70) on sample 515, (−125, −79) on 516 and (−106, −103) on 533. The ledge grab has the same position and facing but slightly different speed, which resets at 534. The verifier checks both histories at every listed point.

## Which speed is limited by the wall?

On this line Mario alternates between standing over 982 at X ≤ −5742 and being just over the void at X > −5742. Wall 768 holds Z at −1828. Each [pair of inputs](charge.csv) aims just outside the edge on the ground and back inward in freefall. Approaching the limit, small changes to lateral motion and stick strength buy one more return.

Starting with the main line through 3580, the following branches reach **adjacent binary32 values** on the next air step. All sticks have no extra buttons. Both begin the air step at Z = −1828. Their sideways motion differs.

| Sticks at 3581, 3582 and 3583 | Air Z velocity | Result at 3583 |
| --- | ---: | --- |
| (−8, −67), (8, −101), (−16, −124) | 400.000244140625 | Wall 768 pushes, landing on 982 at Z = −1828 |
| (−8, −67), (8, −105), (−16, −121) | 400.000274658203125 | No push, still airborne at Z = −1427.99951171875 |

The first value exactly attains the [proved one-plane air limit](../../docs/speed.md#what-the-coq-proof-bounds). The main replay returns at 400.000213623046875, one float below that limit, then gains speed on the next **ground** update. At 3584 the actual Z velocity is +401.120697. After air control it is +400.270721 on 3585, enough to leave the wall.

From the main landing on 3583 the verifier tested all 65,536 raw stick pairs with buttons released. Of these, 30,528 gave freefall. The most negative freefall was −401.120728 at (8, −128). The remaining 35,008 gave stomach slides. The most negative signed field was −401.121643 at (−7, −128), but Mario was already moving at about 90 toward −Z. This exhausts one decision on one landing.

## Return and steering

The later [finish-room comparison](../early-turn/README.md) starts from this same 3584 release. Catching the front of the box platform saves three updates to the chute mouth at a cost of 18.61 speed compared with the improved back-wall return. That comparison also improves the sustained westward reflection to +358.881683. The original sequences below remain reproducible.

The [main exit](exit.csv) steers left through the finish room, then uses C-up at 3607. At 3678 Mario is moving toward +X and +Z. The [working approach](../../hsg/pre-1186/README.md) needs −343.845 at yaw −11826 before the wall. The new line reaches 1186 with a different heading and continues to 1048.

Two more branches from this release are checked in [verify.py](verify.py).

- **Sustained westward motion.** At 3607 use (−94, 32) for 14 polls, (−116, −33) for three, (−16, 119) for two, then (23, 118) twice with C-up on the first. Go neutral. The reflection at 770 on 3630 gives +358.771942 with both horizontal components near −253.69. Mario stays positive for four updates before hitting 779. This is 2.073058 short of +360.845.
- **One-update positive speed.** From 3584 use (0, −117) for 14 polls, press B with the same stick on 3599, then continue without B. Reflecting on 695 gives +373.370636 in backward air knockback, then −16 on 3600.

A separate search used a slightly earlier release. Keep the main route through 3580 and use (−8, −128), (8, −128) to leave at −400.993011 on 3582. Two batches varied the next 24 inputs, including the first-person turn, then used neutral sticks. Of 19,000 and 12,000 proposals, respectively 14,244 and 9,669 distinct decelerating states within each batch retained magnitude ≥297 on 3606. The search checked up to 99 later updates, screening for positions near the upper bend and looking for successive pushes by 903 and 1034 at the same position within 1,200 units of T11. No such pair was found. Different proposals can lead to the same state, and the two batches can overlap.

The [three retained examples](turns.csv) are replayed through the indicated full updates. Distance is 3D from (997.484497, −2369.03833, −5618.12109). Direction error uses the horizontal velocity (−324.573, +78.1337) of Kieran’s reference. The figures do not bound quarter-step distances or rule out other steering.

| Selection | Sample | Distance | Direction error | Signed speed |
| --- | ---: | ---: | ---: | ---: |
| Closest full update | 3693 | 110.14 | 169.28° | −271.55 |
| Similar direction | 3692 | 363.94 | 1.41° | −271.96 |
| Positive speed | 3672 | 204.38 | 123.14° | +315.82 |

## Verification

Use the [guide](../../docs/guide.md) and the Wafel JP Python runtime. The verifier checks the SHA-256 of the first 482 input records. It only changes controller inputs in the slide. It restores intermediate states to try independent branches. The JP setup places Mario by the castle window and uses the game’s warp into PSS. The complete charge and return work both with A released and with A inherited from the castle.

For the stock US comparison, keep Kieran’s original first 482 records and append the remainder of `pads(movie)` in [verify.py](verify.py). Use local movie copies with the original paired castle state and the [US observer](../../hsg/observe-hsg.lua). The main copy ends at 3690. The two other copies branch after 3580 and end at 3583 with the sticks in the air-limit table. Set each copy’s input count accordingly. Pass the logs as `--stock MAIN --gate-stock CATCH PASS`. The checker compares action, facing yaw, signed speed, position and velocity at every aligned sample, rounding logged floats to binary32. It also checks the level and A history. The US comparison covers A released only. Movies, savestates and full emulator logs stay local.

All 3,656 compared updates on the main line matched, as did all 3,549 updates on each air-limit branch. The comparison starts at sample 35. The US replay used Mupen64-RR with the local US ROM identified in the [original measurements](../../hsg/README.md#reproduce-the-original-movie-measurements).

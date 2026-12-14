# Turning east before wall 1135

**Three controller routes from floor 982 avoid 1135 and reach 1189. None launches Mario at nim’s T11 spot.** The most direct one gets to 1189 at −302.689. A different one comes within 0.196 units of the [working bounce](../../hsg/pre-1186/geometry.md) at +283.951. Both of those positions lead to the box star in separate JP tests that change speed and facing once at the wall.

nim identified T11. Kieran developed the T11 and high-speed recordings. The four movies here share the [normal PSS entry and 982 charge](../east-charge/README.md) through sample 3584, at −401.120728. Samples refer to the released-A movie. The inherited-A opening uses one additional poll.

## How to make the turn

Play the `bypass` rows in [inputs.csv](inputs.csv) from 3585. After landing on 3603, let Mario reach the rear wall, then steer west around the room. Press C-up with (−23, −102) on 3626. Use (−32, 58) with C-up released on 3627. Center the stick thereafter. Keep A unchanged throughout.

Mario starts uphill in first-person deceleration at yaw −4975. His negative speed gives him an eastward component of +166.079 at the chute mouth. The east rail initially pushes him back. At sample 3650 he clears X = −5740 at Z = −3234.55, **1,126 units earlier along Z** than the first completed sample east of that line on the fast back-wall return. He avoids 1135 and reflects from **1140 → 1001 → 1198 → 1189**. Each reflection is a change of sign with the last push on the indicated wall. [Observations](observations.csv) include other pushes in the same update.

| First completed sample | Fast rear turn (`quick`) | Early east turn (`bypass`) |
| --- | ---: | ---: |
| Mouth, Z ≤ 4067 uphill | 3614 at −376.784 | 3627 at −361.689 |
| Bend, Z ≤ −1778 | 3630 at −360.784 | 3646 at −342.689 |
| X > −5740 past bend | 3638 at +352.784 | 3650 at −338.689 |
| X > −4000 | 3643 | 3659 |
| X > −2000 | 3649 | 3666 |
| X > 0 | 3669 | 3680 |

The shortcut takes 23 updates from the mouth to the east crossing, versus 24 via 1135. Getting the angle costs 13 updates before the mouth. Mario arrives 12 updates later with 14.095 less speed magnitude. The fast line reflects off 1135 on 3637, then 1007 on 3652, and never hits 1189 through 3710.

Why set up the angle in the room? [First-person deceleration](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L1072) skips ordinary stick steering. On the [previous rear return](../early-turn/README.md), I varied one input at a time on 3609–3637 inclusive. All 256 combinations of B, Z, L, R and the four C buttons with each axis in {−120, 0, 120} left the immediate position, velocity, signed speed, action and facing unchanged and kept the first-person flag. Those 66,816 tests leave multi-update camera changes open.

## The departure from 1189

| Route | Sample | Signed speed | Facing yaw | X velocity | Z velocity |
| --- | ---: | ---: | ---: | ---: | ---: |
| `bypass` | 3686 | −302.689 | +28615 | −117.55 | +278.93 |
| `positive` | 3694 | +294.660 | −6497 | −172.24 | +239.07 |
| `close` | 3696 | +283.951 | −6517 | −166.34 | +230.13 |
| Eight-reflection line | tick 24 | +336.845 | −13916 | −327.49 | +78.84 |

The last two routes take the turn via 1128 and 1129 respectively. On `close`, Mario ends at (1881.808, −2254.765, −5831.855), just 0.196 in 3D from the reference (1881.907, −2254.765, −5831.687). Three updates later Mario is still at X = 1391.28. The working line is already at X = 919.30. At each reached departure I supplied 4,096 facings at intervals of 16 with speed unchanged. None entered freefall in the next five neutral updates with A held.

### Conditional finishes

In JP with A inherited, change just signed speed and face yaw once after the indicated 1189 reflection. Leave the position, action and camera untouched. Center the stick for three updates. Both runs then get consecutive 903 and 1034 pushes at the same point and enter freefall. Use the corresponding [finish inputs](finishes.csv) starting on the next update, holding A throughout.

| Position | Supplied speed | Supplied yaw | T11 | Box breaks | Child appears | Mario uses that child |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `bypass` | +343.125 | −14502 | 3689 | 3746 | 3755 | 3861 |
| `close` | +336.875 | −13895 | 3699 | 3756 | 3765 | 3871 |

Unchanged motion, changing only speed, and changing only yaw each miss the three-update launch. Even supplying the original +336.845 and −13916 at both new positions misses, hitting 1037 and 1038 respectively. These are two working examples with assisted departures. Neither speed is a proven minimum.

## How early would a turn have to be?

[budget.py](budget.py) drops the last three [road constraints](../../hsg/pre-1186/budget.md) and gives Mario the entire mouth-crossing update. Assume a loss of one speed unit per update, no extra net horizontal travel from walls or other effects, and a path passing Z = −1778 at X ≤ −5740. The easternmost upward-facing road or rail triangle there in the Y band −4300 to −3700 reaches X = −5742.973. The calculation allows a perfect turn and free choice of mouth X.

Starting at 376.783966, Mario can travel for 40 updates at or above 336.845001. That gives at most **14,291.36** horizontal units. Reaching the reference 1189 position takes at least **14,477.84** even with just the first bend, including 5,845 to get there from Z = 4067. The gap is **186.48**. From the completed `quick` bend sample the direct gap is already 636.59.

| Reference tick | Target | Last westward updates reserved | Travel missing before those updates |
| --- | --- | ---: | ---: |
| 23 | Before 1189 | 0 | 382.80 |
| 24 | 1189 bounce | 0 | 186.48 |
| 25 | After 1189 | 1 | 129.37 |
| 26 | Before launch | 2 | 75.54 |
| 27 | Launch | 3 | 23.44 |

The last three rows additionally assume each reserved update moves at least 300 west with nonnegative Z displacement, as in the reference. Before them Mario must be at least that far east with Z no greater than the target’s. This closes one way to join late while preserving those movements. A different approach to the overlap remains open.

At the measured mouth speed, a path to the exact bounce with no extra displacement would need **X ≥ −5528.13 at Z = −1778**, about 215 east of that road edge. Alternatively the one-bend calculation needs at least 376.845001 at the mouth to allow a 41st update. Restoring the four road constraints raises the requirement to [377.845001](../sequence-entry/README.md).

### Can a straighter rear flight recover the difference?

For the `quick` schedule, the first 15 air updates must steer far enough west to catch the 695 and 781 corner. The recorded first push starts at X = −5755.123 and Z = 4086.167. For a similar catch assume Z ≤ 4087, Z − X ≥ 9841 at the incoming point and no helpful earlier displacement. From X = −5741.988 that calls for about 12 westward units. Explicitly assume the sum of −VX / 10 is at least 1.2 in those 15 updates. It is 1.313 in the replay.

Use the [front-turn model](../early-turn/budget.py) with lateral component −VX / 10 and thrust (change in magnitude + 2.35) / 1.5. Assume each vector has length ≤ 1.0001 at fixed yaw −32768. The first 15 thrusts then sum to at most √((15 × 1.0001)² − 1.2²). Allow four more at full thrust and deduct at least 8.099 for walking and seven decelerations. From 401.120728 the resulting mouth magnitude is **below 376.803**. The verifier checks those assumptions on `quick`. This conditional ceiling leaves other flights, earlier exits and different actions open.

**Follow-up.** The [lower-speed tests](../lower-t11/README.md) tried alternate actions and a different T11 arrival. With the later landing the ordinary road passes the distance check. The new target at 1189 is +313.211 with yaw −14096 at a different position. The 16-update delay on the controller route remains to be addressed.

## Reproduction and scope

Use the [guide](../../docs/guide.md) and [verifier](verify.py). All four controller routes ran through sample 3710 in Wafel JP with both A histories and no new A press. The stock US released-A replays matched position, velocity, signed speed, facing and action on every sample 35–3710, or 14,704 comparisons including shared prefixes. Use the [observer](../../hsg/observe-hsg.lua) with logs named by route and ending in `-us.csv`. The supplied-motion tests are JP only. The saved inputs are selected examples from a sampled search. These tests and conditional arithmetic checks are outside the Coq proof.

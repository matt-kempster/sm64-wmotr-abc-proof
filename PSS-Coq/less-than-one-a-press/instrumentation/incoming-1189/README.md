# Getting to the incoming line before 1189 from floor 982

**Mario reaches a usable position with all the speed needed for a box-star finish. He is travelling the wrong way along Z.** From normal PSS entry the `turn` replay gets to (1815.069, −2261.496, −5656.777) at **−314.472595** on sample 3670. In a separate JP test, changing only facing from −24158 to −7553 once there produces the wall 1189 reflection, nim’s T11 launch and collection of the box’s child star. There is no new A press. The change of facing is supplied by the test. Reaching that motion with the controller remains open.

nim identified T11. Kieran developed the reference speed and T11 recordings. The [previous test](../lower-t11/README.md#connecting-the-two-results) supplied X = 1720, Z = −5602.562, signed speed −314.2113 and yaw −7554 one step before wall 1189. This investigation tried to generate those conditions from the [normal-entry 982 charge](../east-charge/README.md).

## Three controller returns

All routes share the release at −401.120728 on sample 3584. Play the [inputs](inputs.csv) for one route, then center the stick and leave A as it was on entry. Sample labels align to the released-A movie. The inherited-A opening has one extra poll.

| Route | Sample | X, Z | Signed speed | Facing | What happens with the controller |
| --- | ---: | --- | ---: | ---: | --- |
| `turn` | 3670 | 1815.069, −5656.777 | **−314.473** | −24158 | Misses 1189, hits 1187 on 3672 |
| `near` | 3676 | 1722.584, −5604.087 | −281.019 | −24158 | Passes the desired wall on the wrong heading |
| `angle` | 3701 | 1721.995, −5699.036 | −286.823 | −8009 | Hits 1189 on 3702, then 1038 and 1034 on 3706 without 903 |

The `near` position is 3.000 horizontal units from the earlier target. Supplying the original −314.2113 and −7554 there gives a full pickup. Speed alone and facing alone both miss. The `angle` route is 455 yaw units (2.50°) off the requested facing when it arrives. It uses the other side of the track via 1042 but arrives 27.388 speed units short. These routes are independent.

### Where the speed comes from

The `turn` route uses C-up with (−42, −17) on 3607, the same stick with C-up released on 3608, then neutral. It goes uphill in first-person deceleration. The table attributes each sign reversal to the last wall push of the update. [Observations](observations.csv) preserve repeated and neighboring pushes.

| Sample | Event | Signed speed | Yaw |
| --- | --- | ---: | ---: |
| 3614 | Chute mouth | −370.473 | 0 |
| 3637 | 1135 | +347.473 | 15514 |
| 3652 | 1008 | −332.473 | 1532 |
| 3658 | 1199 | +326.473 | 21564 |
| 3665 | 1194 | −319.473 | −24158 |
| 3670 | Approaching the opposite rail | −314.473 | −24158 |

The earlier `matched` route took 76 updates from the mouth to wall 1189. Here Mario has enough speed for the bounce after 57 updates. The available motion on 3670 is (+231.055, +213.322) in X/Z. He needs to go toward **negative Z** instead. The change in facing is 16,605 yaw units, about 91.21°. This is a substantial turn.

## One change of facing

In JP, with A held across the warp, branch immediately after 3670. Supply only −7553 as the facing yaw. Leave position, signed speed, action, camera and velocity fields as reached. The next deceleration update computes the velocity from the new facing. Keep the stick neutral for five updates, then play the `turn` [finish inputs](finishes.csv) with A held throughout.

| Sample | Result |
| --- | --- |
| 3671 | Last push on 1189 at (1892.810, −2253.625, −5813.218), +313.473 and yaw −14097 |
| 3674 | X = 993.018, Z = −5614.061 at +310.473 |
| 3675 | First quarter-step hits 903 and 1034 together at **+309.473** and enters freefall |
| 3677 | Lands on the second update, as in the lower-speed finish |
| 3736 | Box reacts to the hit |
| 3745 | Star appears with the box as parent |
| 3848 | Mario uses that same child star |

**How precise is the turn?** At this exact state, all 65,536 supplied facing values were checked with neutral stick and A inherited. Only −7553 got the paired push on the first freefall within five updates. The older −7554 reaches the same XYZ after the bounce but leaves at yaw −14096 and clips 1037 on 3674. At −7552 the bounce position changes and Mario hits 1038 on 3674. The [sine and cosine lookup](../../../../../reference-sm64-decomp/src/engine/math_util.h#L27) drops four low bits. In the incoming direction −7554 and −7553 use the same entry. After reflection, −14096 and −14097 fall on opposite sides of a lookup boundary.

**An obstacle for this precise approach.** The [wall reflection](../../../../../reference-sm64-decomp/src/game/mario_step.c#L89) sets facing to twice the wall angle minus the old facing, modulo 65536. That preserves parity. With yaw zero at the mouth, a sequence of these reflections and unchanged headings can only give even yaw. It cannot give −7553. This rules out that exact facing by that mechanism. Other positions, speeds or a different action can change the problem.

**Controller check.** [First-person deceleration](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L1072) skips ordinary stick steering. On each of 3665–3671 I changed one input at a time, holding A and testing all 256 combinations of B, Z, L, R and the C buttons at each of nine stick settings. All 16,128 tests preserved the immediate action, position, velocity, speed, facing and first-person flag. All 65,536 raw stick pairs on 3671 with A alone also left the immediate movement unchanged. These finite checks do not cover arbitrary earlier input sequences.

## Getting the right direction from 1041

One incoming coordinate is only a convenient target. At fixed speed −314.2113 and yaw −7554 the [prepared position check](approach.py) found a successful Z for **every integer X from 1686 through 1940**. The nominal relation is

```
Z ≈ −5602.562 − (X − 1720) × 402 / 681
```

The largest adjustment to that expression in the 255 tests was 0.411. All produced the reference 1189 departure Z within 0.001 and the same outgoing yaw and speed, then the T11 pair four updates later. This checks individual solutions through launch. It gives no general tolerance for Z or proof of controller access.

A separate prepared JP trajectory demonstrates how to get the right direction. From the previous rear replay at 3614, supply (2225, −1919.699, −2556.415), floor 1541 and matching height, speed +337.2113 and yaw −20330 in deceleration. Use 28 neutral updates with A inherited. The reflections are **1050 → 890 → 1048 → 1185 → 1044 → 1186 → 1041 → 1189** three updates apart. At the fourth bounce Mario touches 1183 and ends on 1185. The `upper` continuation then collects the box star on update 201.

| Update | Event | X, Z | Speed | Yaw |
| --- | --- | --- | ---: | ---: |
| 15 | 1044 | 1478.745, −4384.121 | −322.211 | −11646 |
| 18 | 1186 | 2201.442, −4798.035 | +319.211 | −20470 |
| 19 | Two updates before 1041 | 1909.017, −4919.162 | +318.211 | −20470 |
| 20 | One update before 1041 | **1617.822, −5039.779** | **+317.211** | **−20470** |
| 21 | 1041 | **1355.881, −5165.823** | **−316.211** | **−7554** |
| 23 | Incoming | 1769.072, −5631.666 | −314.211 | −7554 |
| 24 | 1189 | 1891.896, −5814.765 | +313.211 | −14096 |
| 28 | T11 | Paired push and freefall | +309.211 | −14096 |

### Where to diverge

**[Follow-up through 1008](../feed-1041/README.md).** Two controller routes reach 1041 and a third uses the shared 1008/1009 rail. All leave toward positive Z. The straight-line figures below omit the required detour around the bend. With road sections included, the old `turn` route is already **258.904 units short** of the 1186 checkpoint on 3652. The later study also checks the final approach direction and a retimed finish.

The [distance calculation](approach.py) measures from each completed sample of the fast `turn` route. Assume unit loss of magnitude per update, no extra net travel from pushes, and allow a straight line to each prepared checkpoint. The last samples passing this optimistic check are 3634 for 1185, 3654 for 1044 and 1186, and **3661 for 1041**. Passing the check leaves steering, walls, slopes and timing unresolved.

The 1041 exit alone overstates the time available. Mario must approach it moving toward negative X. On 3658, after 1199, he is moving toward positive X. The table gives the straight-line travel left after subtracting the distance to each specific position, rounded to whole units. Negative entries fall short even before allowing for turns.

| Target on the prepared route | 3652 at 1008 | 3657 before 1199 | 3658 at 1199 | Last passing sample |
| --- | ---: | ---: | ---: | ---: |
| 1186 exit | +903 | −931 | −1339 | 3654 |
| Two updates before 1041 | +1464 | −302 | −706 | 3656 |
| One update before 1041 | +2009 | +323 | −75 | 3657 |
| 1041 exit | +2506 | +917 | +526 | 3661 |

By 3665, after 1194, even the exit is 740 units too far away. **Prioritize changing the approach to 1008 on 3652.** Aim for 1186 or the last update before 1041. Search earlier inputs that alter the path into 1008, since ordinary steering is unavailable during this deceleration. This timing screen concerns the recorded positions and speed magnitudes. Other approaches to 1041 could have different timing.

## Reproduction and limits

See the [guide](../../docs/guide.md), [verifier](verify.py), [saved movement](observations.csv) and [position and distance checks](approach.py). The controller routes come from sampled variations of the flight, finish-room steering and C-up timing. All three were checked in JP with A released and inherited and no new press. The released-A stock US logs agreed on action, XYZ, velocity, signed speed and yaw at samples 35–3720 inclusive, 11,058 comparisons including shared prefixes. The three assisted pickups were checked in JP. Rows labelled `from_pair` count from the launch at zero. The saved controller movies contain no supplied turn. The results are replay tests and conditional calculations outside the Coq proof.

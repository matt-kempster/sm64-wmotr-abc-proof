# A late 1042 turn into 1189

**1042 → 1189 → nim’s T11 → box-star pickup works in a prepared JP replay.** The game produces both turns and the star comes from the box. The controller-only route remains open. nim identified T11 and Kieran developed the high-speed and T11 recordings.

The [angle route](../incoming-1189/README.md) from floor 982 gives a useful comparison. On sample 3698 Mario is moving west at +289.823 and yaw −10199. On 3699 the pushes are 1042, 1042, 1041, 1042. He leaves at −288.823, yaw −8009, then reaches 1189 on 3702 and misses the pair. There are three separate ways to complete the route if we supply motion once.

| Branch point | Reached speed, yaw | Supplied speed, yaw | Speed at T11 |
| --- | --- | --- | ---: |
| Before 1042 at 3698, also changing position | +289.823, −10199 | +336.896, −9902 | +329.896 |
| Actual position at 3700 | −287.823, −8009 | −335.120, −8272 | +330.120 |
| Actual position at 3701 | −286.823, −8009 | −334.440, −8240 | +330.440 |

The first trial supplies (1590.64099, −2277.37793, −5485.00342) in first-person deceleration. Mario touches only 1042 on 3699. His exit at (1325.459, −2281.074, −5295.612) is about 4.70 horizontal units from the controller exit. He needs 47.073 more speed magnitude and 297 yaw units of change at that exit for this example. The game turns him east here and west at 1189 on 3702. He skips 1041 throughout the seven updates after setup. The other two branches retain the recorded earlier contact with 1041 and change only signed speed and facing. At 3700 the difference is 47.297 in magnitude and 263 yaw units (1.44°). Supply of these values remains the missing step.

## The paired push can still miss the landing

The first trial ends the fourth quarter on 3705 at X = 919.198608, Z = −5600.089355. On the next update the walls push Mario back onto the road side. The [verifier](verify.py) checks 65 first-stick choices by 33 second-stick choices with A inherited. All 2,145 combinations land on the second update, 1,713 on 1033 and 432 on 1032. These are sampled directions and neutral, with no claim about all inputs. The launch has a useful margin after the paired push.

A different supplied approach into 1042 at +336.092 and yaw −9790 gives the same two reflections and the same 903 → 1034 pair at +329.092. It ends at X = 918.922241, Z = −5600.223145. On the next neutral update 903 pushes Mario out. Testing just the pair would count this miss as a success.

## Checking the finish

The [search notes and source](search/README.md) explain how the 12-quarter approach from 1189 was found and why the ordinary uphill return looks too long for the prepared 1042 setup.

All three positive trials use the same [stick inputs](finish.csv) after the pair, then neutral. With A held before the warp and no new press, Mario lands on 1033 on update 2, starts an airborne butt slide on 3, and starts a ground pound on 58. The box reacts on 60, its star appears on 69 and Mario uses that same star on 175 (sample 3880). The check follows the child’s parent and verifies the exact object used. With A released throughout, all three still launch and land. On update 39 the vertical velocity after the finish-chute bounce is +9.375 instead of +33.5. The box stays intact with these inputs. These are JP replay checks, outside the Rocq proof. They establish neither a minimum speed nor impossibility of an unassisted finish.

Use the Wafel Python and local movie in the [guide](../../docs/guide.md) with `instrumentation/late-1042/verify.py` and `--sweep`. No movie or emulator state is distributed.

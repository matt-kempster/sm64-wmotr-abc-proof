# The upper rail from normal Princess’s Secret Slide entry

**Mario can reach the charging loop and the eight-reflection starting position by controller input. He loses the required motion between them.** The loop runs at about 201 speed near its limit. The known launch uses +360.845 while facing west and slightly downhill. A run with A held from before entry collects the box star if four launch values are supplied once. The corresponding controller-only run leaves the box intact.

nim identified the T11 overlap. Kieran made the T11 and speed-buildup recordings. The crossbeam approach branches from the early part of Kieran’s speed buildup.

## How to enter the loop

The [follow-up at both rail entrances](../upper-alternatives/README.md) uses this approach to enter a second charge and tests a direct route to wall 1044.

1. Follow the released-A recording through 513 inputs. Use (8, 127) on sample 514 to land on the crossbeam. Let go of the stick for 17 updates. Mario stops at (2104.949, −1370, −1698.353).
2. Walk toward the right end with the 12 sticks on samples 532–543. Wait through 562. Walk uphill for five updates and hold Z for three with a neutral stick. Mario crouch-slides off the uphill side facing yaw 0.
3. Steer back toward the crossbeam on the way down. The front wall stops Mario at Z = −1618. Sample 586 lands him backward at (2275.925049, −1826.068359, −1618), speed −9.251571. This puts him on the narrow edge of floor 1541 in the freefall landing action.
4. On each pair of updates, slide just outside the edge and use the next air step to land just inside it. The floor test switches at X = 2276. The [entry inputs](entry-inputs.csv) complete 1,312 pairs and start another on 3211. The [exit inputs](release-inputs.csv) then leave the rail. All sample numbers below refer to completed controller records. For the inherited-A prefix, add one from the crossbeam onward.

The direct dive approach also reaches this edge. In the US game with A already held it lands on sample 519 at +99.910 facing yaw 32223. All 65,536 next sticks tested in JP with only A held produced a ground butt slide (35,539) or an airborne butt slide (29,997). The crossbeam gives time to turn around before the fall.

## How fast Mario gets

| A released | A inherited | Event on the controller path | Signed speed |
| ---: | ---: | --- | ---: |
| 586 | 587 | Backward landing at the foot of the crossbeam | −9.252 |
| 2086 | 2087 | 750 full cycles | −120.369 |
| 3086 | 3087 | 1,250 full cycles | −191.132 |
| 3210 | 3211 | 1,312 full cycles | −199.881 |
| 3211 | 3212 | Freefall just outside the edge | −200.874 |
| 3212 | 3213 | Stick (−8, −105) gives a side push to X = 2225 | −200.023 |
| 3213 | 3214 | Stick (16, −120) starts a stomach slide | −201.014 |
| 3214 | 3215 | Next sliding update uses the capped velocity | −98.982 |
| 3223 | 3224 | Within 0.008 units of the prepared launch, yaw −71 | −87.556 |

**Staying on the rail.** The JP [entry check](entry-replay.py) tried all 65,536 unbuttoned next sticks from sample 3211. There were 8,420 returns to the edge, 2,690 landings at X = 2225 and 54,426 still in freefall. The fastest return to the edge used (18, −72) and gave −199.999527. An alternative continuation with (8, −69), (−11, −123) returned at −199.977829 and departed again at −200.967178. That branch stays on the charging line longer. It is separate from the exit in the table.

The [geometry and two prepared sweeps](charge.md) explain why the cycle stalls. From Z = −1618 an air quarter-step at 200 speed toward −Z covers the 50 units to the perpendicular wall. On the ground the floor normal moves the threshold to about 200.993. Simply continuing this narrow cycle cannot reach the known launch speed under the stated displacement assumptions. The short sweeps leave other actions, delayed returns and different walls open.

**Leaving the rail.** The perpendicular wall provides a useful exit. The next [sliding update](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L209) lets Mario move at about 201 for one update but scales his stored slide velocity to 100. In each A state, a test of neutral and 48 stick directions crossed with all eight combinations of B, Z and C-up held each choice for three updates from the X = 2225 landing. All 392 stayed in a stomach slide. Maximum speed magnitudes over those updates were 201.014, 100.992 and 100.992. This covers fixed controls over three updates.

## Testing the eight reflections from the reached position

The actual exit ends at (2224.994141, −1936.918213, −2729.600586), just 0.00779 units from the [prepared start](../pre-1186/geometry.md). Mario is moving mostly toward −Z, with horizontal velocity (+0.605, −87.554). The first movement on the working line is mostly west, with velocity (−343.866, −106.041). The position alone does not provide the approach.

The JP [route check](route-replay.py) keeps Mario’s position and floor and tries all 16 subsets of four changes once at sample 3223 or 3224. These set the action to deceleration, enable first-person camera mode, supply signed speed +360.845001 and set facing yaw −19498. With 27 neutral updates, only the complete set in each A state gave the eight scheduled reflections and the consecutive pushes at T11. The [deceleration code](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L1072) checks for a slide when first-person mode is absent. Setting the action alone cannot keep Mario in deceleration on this slope.

With all four changes the wall sequence is **1050 → 890 → 1048 → 1183 → 1044 → 1186 → 1041 → 1189**, one reflection every three updates. Update 17 has −343.845 and yaw −11826. On update 27 Mario contacts 903 then 1034 in the same wall resolution at +333.845. The old (−127, −127) landing stick leaves him airborne here. Stick (−100, 74) lands him at +333.995. The complete finish below uses (−125, 83) instead.

## Does the box star follow?

The [finish inputs](finish-inputs.csv) start immediately after the launch point and include 27 neutral updates. The same inputs were tested with A released or inherited, each with and without the supplied launch. In JP both unchanged controls left the box intact. Both supplied launches gave T11 and a landing. Only the inherited-A version of this finish collected the box star. The [US game](finish-us.csv) also reproduced the inherited-A pickup and its unchanged control. The two US runs used byte-identical movies and starting states. The box child and Mario’s used object both identified the same star on sample 3423.

| Held-A sample | Update after launch | Result with the supplied launch |
| ---: | ---: | --- |
| 3251 | 27 | T11, both walls and freefall |
| 3252 | 28 | Lands back on the slide at +333.993 |
| 3288 | 64 | Rebound with vertical speed +37.5 |
| 3289 | 65 | Vertical speed +33.5 with A held |
| 3308 | 84 | Box enters action 3 |
| 3317 | 93 | The box’s own spawned star appears |
| 3423 | 199 | Mario’s used object is that star |

With A released, vertical speed after the same rebound is +9.375 on update 65. The [ascent check](../../../../../reference-sm64-decomp/src/game/mario_step.c#L519) quarters +37.5 when its conditions apply. This explains where the two finishes diverge. Other released-A continuations remain open. The held-A control carries A in from before PSS with no new press. Supplying the four values is a diagnostic change, so this pickup is conditional.

## Reproduction and scope

- To watch the controller-only US approach, use the workspace pair `build/pss-tyler/top/aligned0.m64` and `build/pss-tyler/top/aligned0.st` together. This zero-A movie shows the charge and the missed launch. It ends at sample 3251. No launch change is included.
- Use the workspace Wafel JP Python. Give [entry-replay.py](entry-replay.py) the private local variant `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64`. Add `--all-sticks` for the sample 3211 sweep. [JP entry milestones](entry-jp.csv)
- Give [route-replay.py](route-replay.py) the same movie and `--scan` to repeat the exit controls. For inherited A use `held-adaptive.m64` from the same directory with `--held --scan`. The verifier checks the appropriate prefix digest, runs the [castle warp](../../normal-entry/replay.py), and uses only controller inputs in PSS until the isolated launch tests. These checks begin from a normal PSS spawn. They do not establish a route from a new save through the castle.
- Give [finish-replay.py](finish-replay.py) both movie paths, released first and inherited second. It checks the four cases against [JP finish milestones](finish-jp.csv), including the parent of the star and the object Mario used. The reference save already has 120 stars.
- [US controller milestones](route-us.csv) use the [stock US observer](../observe-hsg.lua). The inherited test starts with A down in the castle. Both US traces reached their final samples, 3251 and 3252. Position, velocity, forward speed, facing, slide yaw, action and floor height matched JP on every sample from the branch through the end. The emulator wrapper timed out waiting for shutdown after completing the logs. The report excludes the original movies, states and ROM.
- To reproduce the full inherited-A finish, keep the first 514 inputs of the held prefix, apply [entry-inputs.csv](entry-inputs.csv) and the first 12 [release inputs](release-inputs.csv), then append [finish-inputs.csv](finish-inputs.csv). Keep A held in addition to all listed buttons. The control changes nothing. For the diagnostic only, supply the four values above at the end of sample 3224, before advancing the next input. The [US finish table](finish-us.csv) records that sample after the change. The velocity components are still from the stomach slide until the next update. Both runs logged through 3423 with zero fresh A presses. The selected action, facing, position, forward and vertical speed and box-action observations after launch match JP.
- This is a finite movement study. A different speed source or a route that joins later at 1044 could still work. For another upper charging site, the first measurements to make are clearance for a roughly 90-unit quarter-step at 360 speed and whether the exit can enter first-person deceleration before a second ordinary ground slide update.

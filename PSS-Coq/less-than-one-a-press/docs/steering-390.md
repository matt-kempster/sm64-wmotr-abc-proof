# Can Mario turn by 390 at high speed?

**Yes, in several controller replays. The location is the remaining obstacle.** We can turn exactly 390 units in either direction at over 350 speed, and retain a 512-unit adjustment through a backward rollout. None of the demonstrated fast turns occurs after the last reflection on 770 in the [repeated 1042 route](wall-ranges.md). A change of 390 units is about 2.14°.

In the [wall calculator](wall-orders.md) open **Facing and travel by wall** and select **Inspect ±390 and ±512 steering**. Select an example to inspect its sticks and motion. Switch to A up for the same controls without inherited A. The labels refer to the change with A held. Facing differences wrap at 65536. Speeds below are signed forward speeds. Travel is measured separately after contact.

The JP tests use the normal window warp from a castle approach that can be prepared. A is held from before entry or stays up. In PSS only controller inputs change. Kieran made the reference recordings and nim identified T11. This is a source review, finite testing and a conditional slide calculation. The [existing Rocq result](../proofs/Yaw1201.v) covers specified ordinary turns and a budget for walk and slide edits. None of these tests proves that all possible movement transitions are known.

## New camera option on the last walk

[Fixed Camera](../instrumentation/fast-reset/fixed_r.py) can change the available raw stick angles even when position, speed, velocity and facing immediately before the walk are identical. At idle after the warp, use Start, three centered polls, down, center, down, center, right, two centered polls, Start, center. Down is (0, −100) and right is (100, 0). Keep A as selected throughout. These thirteen setup polls are excluded from later movie sample labels.

The menu selects the fixed alternative for R. Holding R can fix the camera position and set camera yaw from its focus and position. The next intended yaw combines that camera yaw and the raw stick direction. See `ingame_menu.c` 2631–2742 and 2984–3000, `camera.c` 3191–3211, `mario.c` 1294–1306 and `mario_actions_moving.c` 438–465 under `reference-sm64-decomp/src/game`. This changes which exact angles fit inside the ordinary ±2048 walking limit.

**Same stick, one extra button.** On batch2-1181, R on 3625 alone changes camera yaw from −3490 to +692. The same C-up stick on 3626 gives facing −4096 instead of −5463 at identical −359.098602 speed. The 1367-unit difference sends Mario into 698. His facing resets and he stops. This is a comparison between histories.

**Exact turns that survive the chute.** Keep the [batch2-1181 inputs](../instrumentation/fast-reset/heading_replays.py) through 3625, adding R over the indicated inclusive range. On 3626 release R and press C-up with the given stick. Follow with (0, −120) and then center. Both A histories work.

| R held | Stick on 3626 | Facing change on 3626 | Speed | Next three turns |
| --- | --- | --- | ---: | --- |
| 3608–3625 | (−124, −15) | −6144 → −5754 (+390) | −359.099 | 770 on 3632, 779 on 3638, 770 on 3644 |
| 3616–3625 | (−125, −79) | −6144 → −6534 (−390) | −359.099 | 770 on 3631, 779 on 3636, 770 on 3641 |

The [walk search](../instrumentation/fast-reset/fixed_walk.py) tried no R and each single continuous R interval in the preceding 22 polls on six setups. It retained the same pre-walk motion fields, computed distinct outputs from the raw stick lookup and replayed one input per predicted facing. On batch2-1181 the set grows from **427 to 3866** walking yaws. Neither exact ±390 choice is in that setup's no-R lookup. Neither line gets the required late turn. The +390 line leaves its last 770 at +341.099 with yaw −27014.

The [road check](../instrumentation/fast-reset/fixed_returns.py) starts with 13,246 JP departures in deceleration at or below −300 per A history. Both exported start tables agree. Of these, 11,247 use a last-walk yaw absent from the no-R set for that prefix. These rows are samples and can overlap. Their static projections include 935 visits to 1189 across 21 turn orders. Two orders pass the ordinary angular test for the −14033 direction allowing unrestricted entry. No projected T11 pair occurred. Five selected lines replayed in JP in both histories, with no pair or pickup through 3730 or earlier level exit.

| Selection from the added angles | R interval | Sample at 1189 | Speed | Facing |
| --- | --- | ---: | ---: | ---: |
| Closest facing, batch2-1181 | 3615–3625 | 3702 | +283.099 | −13642 |
| Closest position, batch10-5570 | 3623 only | 3687 | −301.784 | +28467 |
| Fastest magnitude, batch1-243 | 3607–3625 | 3686 | −302.884 | +28617 |
| Fastest positive, batch0-4828 | 3603–3606 | 3690 | +297.483 | −5792 |
| Additional order, batch10-6916 | 3624 only | 3696 | +292.784 | −10160 |

The closest XZ position is 0.191 units from the 3690 reference. Its negative-speed heading is wrong. The additional order is absent from the original 24-order catalog. R on 3624 then C-up (−77, −122) on 3627 gives **770 → 779 → 770 → 1128 → 1210 → 1056 → 1014 → 1200 → 1190 → 1042 → 1189**. It replaces 1199 with 1200, which shares its normal. The original catalog stays separate so its denominators remain reproducible.

## Use two sticks to steer through a landing

There are two controls. The last airborne stick changes the lateral velocity that gets carried into the landing. The first slide stick rotates that vector again before Mario aligns his facing. See `mario_actions_airborne.c` 215–251 and 1631–1655, and `mario_actions_moving.c` 159–273. The combination can produce a larger or more precise change than varying just the second stick. The [JP comparisons](../instrumentation/fast-reset/air_turn_390.py) test each stick separately and both together.

**Dive to backward rollout.** Start with the [14485 dive schedule](../instrumentation/fast-reset/rollout20560.py) and use B with (0, 127) on 3602. Use no buttons on the two steerable polls. On 3605 use B with (0, 127). For each of the comparison columns the unused stick is (0, 127). Both A histories work.

| 3603 air | 3604 slide | Neither | Air only | Slide only | Both | Speed on 3605 | XZ travel on 3605 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (−113, 40) | (−65, 101) | −51 | +234 | +224 | **+512** | −356.987 | 356.988 |
| (94, 75) | (60, 104) | −51 | −275 | −295 | **−512** | −356.992 | 356.992 |

The earlier fixed-landing sweep topped out at +499. The new pair attains the full +512 limit. Mario carries the change into the rollout before wall 735 interferes on 3606. This is the strongest demonstrated carry here.

**Jump kick to butt slide.** Use the kick-punch prefix through 3624. On 3625 use the walking stick below. On 3626 use B and C-up together with (−34, −128), then (0, −120) on 3627 and center on 3628. Unused inputs for the two-stick comparison are centered.

| Walk | 3629 air | 3630 slide | Air only | Slide only | Both | Speed on 3630 | Centered 3631 |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| (−75, −126) | (−85, 85) | (44, −124) | +212 | +153 | **+390** | −351.471 | −97.220 |
| (−35, 47) | (115, 25) | (−18, −114) | −309 | −96 | **−390** | −351.140 | −97.265 |

With inherited A, both travel over 349 units on 3630. Their stored slide vector is already capped to 100. All 21 tested next inputs per case leave speed magnitude below 100. A up gives moving punch in place of the kick and speeds −93.792 and −93.017 by 3630.

**Airborne butt slide.** On upper-889 at poll 522 every integer change **−512 through +512** occurred in a sweep of all 65,536 raw sticks for each A history. From facing −29618, (−128, 110) gives +390 at +105.968 and (60, 52) gives −390 at +105.965. This gives precise control on the upper road. Access at the needed speed and location remains open.

## Keep the crouch-slide turn by braking

From batch2-1181 through 3624, use the following two polls and center. Both histories give the same result. The [JP checks](../instrumentation/fast-reset/slide_phase.py) compare Z alone to Z plus C-up. Both turn on 3626. C-up sends the next update into braking, which preserves much more speed.

| Walking stick 3625 | Z and C-up 3626 | Facing change | Speed on 3626 | Next speed with C-up | Next speed without | Stop on 770 |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| (−71, −128) | (40, −68) | −6084 → −5694 (+390) | −350.309 | −348.909 | −96 | 3632 |
| (−35, 47) | (−123, −70) | −6144 → −6534 (−390) | −350.726 | −349.326 | −96 | 3631 |

Braking hits the signed-speed test in `slide_bonk` at moving 137–145. A large negative speed fails the positive threshold, so the collision stops Mario. An ordinary deceleration reflection would behave differently.

## Why the late turn is still missing

On five controller lines with both A histories, all **580** observations from just after the last 770 through the second 1189 or neighboring 1190 retain deceleration, first-person input and above-slide input. First-person suppresses the ordinary action checks. Without that bit, above-slide would still take priority over walking, B and Z on this terrain (moving 467–477 and 1072–1118). On batch2-1181, holding Fixed R on 3630–3670 changes the camera by +8004 units at 3665 with identical motion. The shorter 3664–3665 tap changes the camera by −6735, also with identical motion.

**The stored slide yaw matters.** From 3666 through 3674 on batch2-1181, facing entering each update is −13005 while slide yaw remains −5463. The wall response rebuilds the slide velocity components without replacing slide yaw (`mario.c` 374–382). The first slide poll uses that earlier angle for stick orientation. The separate [conditional calculation](../instrumentation/fast-reset/slide_phase.py) uses the recorded values and binary32 operations before the new ground step. The flat-slide examples above match the calculated direction, speed and velocity components.

Of 589,824 raw stick and poll combinations in the nine windows, **2,996** would change facing by +390 if Mario were already able to perform the first slide update. At 3667, (71, −13) would give facing −12615, vector yaw +20153 and speed −316.552 before collision. The fastest candidate per poll was replayed on both real histories. All 18 stayed in deceleration with unchanged motion. The simulated slide cannot be counted as a reachable action or evidence that the subsequent walls and speed would work.

Crawling also uses the ±2048 walk adjustment but its usual stationary entry stops Mario. Twirling and lava controls lack a demonstrated PSS trigger. No new controller action has been established that turns during the uninterrupted deceleration itself.

**[Follow-up on the slide and the drop](slide-gate.md).** A paired controller test isolates the C-up request. Even granting the slide, all 2,996 exact turns stay grounded. On other routes we verified freefall and restored stick control above 306 speed, but the heading is unfavorable. Prioritize a different reflection before takeoff. The 390 requirement applies to the specified turn sequence. A different sequence needs its own calculation.

## Reproduction

Using [the local guide variables](guide.md) in PowerShell from the workspace, run

```powershell
$study = "$pss/instrumentation/fast-reset"
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/fixed_r.py" $movie
& $python -B "$study/air_turn_390.py" $movie --sweep
& $python -B "$study/slide_phase.py" $movie
& $python -B "$study/fixed_walk.py" $movie
```

With the [wall-range calculator](wall-ranges.md#reproduction) built, run in Ubuntu-24.04 from the workspace

```sh
cd build/pss-tyler/corner-study
../bend1200/located positions < ../fixed-r/held.starts > ../fixed-r/held.turns
```

Then run `& $python -B "$study/fixed_returns.py" $movie` in the original PowerShell session. The wall-range regeneration commands also rebuild the eight steering comparisons. No ROM, savestate or movie is included.

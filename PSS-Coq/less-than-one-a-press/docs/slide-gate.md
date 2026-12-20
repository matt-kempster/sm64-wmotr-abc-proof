# Why the +390 slide never starts

**A C-up tap on 3626 lets Mario keep the charge by suppressing the slide.** The same request still suppresses it on 3667. Even granting the turn on the road from 1055 to 1014, every tested first slide step stays grounded. The stored slide velocity then loses most of the charge. I would deprioritize further stick changes on this segment.

These are JP [controller replays](../instrumentation/fast-reset/slide_gate.py), source checks and separate finite geometry calculations. The tests use Kieran’s opening, the ordinary window warp after a prepared castle approach and a controller-only floor 982 charge. A stays held from before the warp or stays up. No new A press or in-level state edit is used. nim found T11. The [390-unit target](wall-ranges.md) applies to specific repeated wall orders. It does not by itself give the position and speed for a pickup.

## Isolating the C-up tap

Use [batch2-1181](../instrumentation/fast-reset/heading_replays.py) through 3625, stick (−20, −79) on 3626, center on 3627, (71, −13) on 3628, then center. Between the two replays change only whether C-up is tapped on 3626. The centered 3627 is deliberate. It lets both branches enter deceleration, one through neutral input and one through first-person input.

| Sample | No tap | C-up tapped |
| --- | --- | --- |
| 3626 | Walk −359.098602 | Walk −359.098602 |
| 3627 | Decelerate −358.098602 | Decelerate −358.098602 |
| 3628 | Butt slide −350.928253, yaw −4974 | Decelerate −357.098602, yaw −5463 |
| 3629 | Butt slide −97.172600 | Decelerate −356.098602 |

On 3627 both branches have identical position, velocity, facing, contacts, action and camera yaw. Mario is on 778 at (−6705.157, −4573.044, 3921.145), facing −5463. The first two updates also match the original motion. On 3628 the input words differ only by `INPUT_FIRST_PERSON`, 0x89 versus 0x99 with inherited A and 0x09 versus 0x19 with A up. The motion results agree across A histories.

The original line uses (0, −120) on 3627. Omitting C-up or delaying it until 3627 now leaves Mario walking that update. He slides on 3628 and falls to −97.155220 by 3629. **Walking checks for a slide before it checks first-person input. Deceleration reverses that priority.** That explains why the delayed tap permits one fast slide even with the bit present. Holding C-up from 3626 through 3674 gives the same motion as the original tap.

## What the game does on 3667

1. Mario moves before the camera updates. On 3626 the [slide camera](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/camera.c#L2533-L2543) sets `CAM_MOVE_C_UP_MODE` (0x2000) after the walk. Releasing C-up leaves this request set.
2. [Each poll](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1373-L1395) rebuilds Mario’s input from scratch. Walking and deceleration allow first person, so the pending request regenerates 0x10. On 3627 the slope bit is absent. [Walking](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L777-L805) calls `begin_braking_action`. Negative speed here selects deceleration.
3. On 3628–3702 the slippery road supplies `INPUT_ABOVE_SLIDE` (0x08) every update. [Deceleration](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1118) only considers sliding, jumping, attacking, walking or Z when 0x10 is absent. The normal path reduces speed magnitude by one and takes a ground step. A very slippery wall can reflect Mario without changing this action.
4. The [candidate](steering-390.md) (71, −13) on 3667 produces intended yaw +1887 and magnitude 32. With inherited A the input changes from 0xb8 to 0x99. Neutral input has cleared, yet both 0x10 and 0x08 remain. Mario keeps facing −13005 and goes from −319.098602 to −318.098602. The slide calculation that would give −12615 and −316.552 never runs.

The camera stays in slide mode 9 throughout 3627–3702. The normal commands to leave the stationary first-person view do not apply here. On the centered continuation Mario first switches out of deceleration on 3812, entering stationary first person at zero speed. See [the existing camera analysis and local Rocq results](../instrumentation/fast-reset/flags.md).

**Controller checks.** On each of 3627, 3628, 3645, 3666, 3667 and 3674, test all 256 combinations of B, Z, L, R and the four C buttons for one poll with the specified stick, then center for seven. Use (0, −120) for 3627 and (71, −13) otherwise. Across the two A histories all 3,072 trials matched the original motion and retained both camera bits for eight updates. Separately, the [pause and camera menu sequence](../instrumentation/fast-reset/fixed_r.py) started once at each sample 3627–3674 gave 96 trials and 4,944 matching post-resume comparisons through 3702. These tests do not enumerate all controller histories.

## Could the first slide carry the charge?

The [conditional calculation](../instrumentation/fast-reset/slide_exit.py) takes each actual state just before samples 3666–3674 independently and asks what a first slide would do there. The downhill facing test selects a butt slide in all nine cases. Both JP baselines match the reconstructed deceleration steps including the final positions, floors and wall pushes. Only the hypothetical slide uses the [slide formula](../instrumentation/fast-reset/slide_phase.py) instead. The two histories have identical starting data, so each sample is counted once.

| Samples | Raw stick and sample pairs | Exactly +390 | First slide result |
| --- | ---: | ---: | --- |
| 3666–3673 | 524,288 | 2,692 | Grounded without a movement wall push |
| 3674 | 65,536 | 304 | Grounded, final wall 1014 |

The [ground step](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L258-L339) needs a floor more than 100 units below Mario on one quarter step to leave the road. **Every quarter step rose.** The smallest rises were about 2.660 units overall and 2.954 for the exact turns. On 3667 alone all 327 exact turns rise by at least 9.931 per quarter.

[Sliding](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L199-L216) copies the fast components for this movement, then limits the stored slide vector to length 100. An ordinary second butt slide starts from that smaller vector. B and Z do not provide an immediate exit. At 3674 even the [slippery wall response](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1395-L1407) uses the limited vector times 0.9. With slide yaw +20153 and wall normal −20277 it would send the vector toward −27939 at about **90** horizontal speed. A large signed forward speed displayed on the same update would be misleading.

## Where freefall really does restore control

The [deceleration calculator](../instrumentation/fast-reset/slide_gate.cpp) scanned 133,342 archived start rows, including overlapping histories. It stops on the first 1014, drop, unsupported movement, speed magnitude below 280 at the start of an update or after 3730. Of 34,484 rows beginning 770 → 779 → 770, none dropped before the next turn. Following 1128 → 1209 → 1055, 3,861 of 5,351 turned next on 1014 and 1,490 turned elsewhere. None dropped before that next turn. The 20 cases through 1128 → 1210 → 1056 all turned on 1014. Of the 1,490 alternatives, 1,363 later dropped via 1007, at most 285.884 in magnitude. The other 127 reached the cutoff.

Three controller replays confirmed the timing. Both bits are on when Mario leaves the road. Freefall disallows first person, so the next input poll clears the request and leaves 0x10 off. All three drop over floor 1653 at Y −8191.

| Last turns | Drop sample | Speed on drop | Speed next poll centered | Facing |
| --- | ---: | ---: | ---: | ---: |
| 1055 → 1007 → 1201 → 1193 → 1188 | 3703 | −285.884 | −283.534 | +29502 |
| 1130 → 1140 | 3670 | +318.884 | +317.534 | +13004 |
| 1212 → 1054 → 1019 | 3680 | +308.884 | +307.534 | −27644 |

On the last two routes, using (71, −13) changes XZ velocity while retaining the facing and +317.617 or +306.155 speed respectively. Adding B gives a dive below 50. Z gives a ground pound at zero forward speed.

The calculator found 5,171 drops after the three opening turns, 243 at speed magnitude ≥306. All 243 were above 1653. Of those, 87 last turned on 1140, 150 on 1019 and six on 1156. The smallest angle from the signed travel ray to (919, −5600) near T11 was **61.994°** on row 2/261 via 1140. [Ordinary freefall](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L216-L251) rebuilds the vector from the same facing each update with at most 10 sideways speed. That is under 1.88° at forward speed ≥306. Even allowing 2° in either direction, the nearest straight approach misses the reference point by over 2,140 XZ units. This diagnostic ignores height, pushes, later collisions and action changes. It does not exclude paths using them.

**Priority.** Look for a different wall order that redirects Mario before a drop or a landing on usable road. Screen for direction and a second fast movement before optimizing the stick. Revisit the slide between 1055 and 1014 if a new prefix changes the action and access to an edge. The complete controller-only pickup remains open.

## Reproduction

From the workspace with the [guide variables](guide.md) in PowerShell, run

```powershell
$study = "$pss/instrumentation/fast-reset"
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/slide_gate.py" $movie
& $python -B "$study/slide_exit.py" $movie
```

For the separate archived survey use the [bend inputs](bend1200.md), [Fixed Camera starts](steering-390.md) and [static road files](wall-ranges.md#reproduction). From the workspace in Ubuntu-24.04 run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/slide-gate
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include \
  "$study/slide_gate.cpp" -o build/pss-tyler/slide-gate/gate
cd build/pss-tyler/corner-study
cat ../bend1200/bank ../bend1200/aim ../fixed-r/held.starts | ../slide-gate/gate > ../slide-gate/drops
tail -16 ../slide-gate/drops
```

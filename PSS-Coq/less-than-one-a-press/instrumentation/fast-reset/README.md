# Can the fast return turn before 1135?

**No tested input after the yaw reset turned Mario early.** The floor 982 route can keep −376.783966 and change which wall determines the first reflection. That choice happens one input *before* the reset. The alternate line still touches 1135, then 1139 sends Mario across the track. Repeated turns use up the speed before Mario gets near nim's T11. Neither line reaches the box star.

nim identified T11. Kieran made the reference movies. The JP Wafel replays start with the prepared castle approach, ordinary window warp, PSS idle spawn and [982 charge](../east-charge/README.md) through 3584. A is either up throughout or held from before entry. Some button tests release inherited A once. All in-stage changes use controller input alone. Saved prefixes repeat the same earlier inputs.

## How to reproduce the different turn

Use the [fast44 inputs](../air-1044/starts.py) from 3585 through 3606. On 3607 hold C-up with one of the two sticks below. On 3608 use (0, −120) without C-up, then center the stick. [JP replay](lines.py)

| Sample | C-up with (−128, −128) | C-up with (11, −39) |
| --- | --- | --- |
| 3607, rear wall 735 | X −5900.721680 | X −5778.870117 |
| 3608, yaw resets to 0 | −382.783966 | −382.783966 |
| 3614, chute mouth | −376.783966 at X −5900.721680, Z 3817.371826 | −376.783966 at X −5895, Z 4044.626221 |
| 3637 | 1135 gives +353.783966, yaw +15514 | Still at −353.783966, yaw 0 |
| 3638 | Moving east | 1139 gives +352.783966, yaw +6614 |

On the second line, 696, 695, 781 and 758 push Mario on 3614. Those pushes displace him **116.13 units west** and leave him about **227.25 units behind** the first line along Z. His facing stays zero. At the bend the same update includes 1136 and 1135 before the final push on 1139. The heading only changes after contact with 1135.

The [3607 screen](lines.py) tried all 65,536 raw sticks with C-up and inherited A. There were 225 cases without the moving sidestep. The remaining inputs gave 371 combinations of position, facing and camera yaw on 3607. Replaying a representative of each group with both A histories gave 44 stops at 3614, 295 first turns on 1135 and 32 first turns on 1139. We also replayed **all 242 raw sticks in the 1139 groups** under both A histories. Each touched both 1135 and 1136. Grouping the other sticks makes no claim about equivalence of all future inputs.

The 242 alternatives share the same 15 sign-changing turns through 3684. The sequence starts **1139 → 1063 → 1140 → 1062 → 1140**. Their farthest east completed position by then is X −2517.192871 at 3683. The [direct 1510 launch](../contact-306/README.md) starts near X +993. On 3684 the remaining magnitude is 306.783966. One more unit loss puts it below even the [305.959595 threshold](../../docs/t11-facing.md) for touching both walls under the direct ground-step assumptions. The replays check each update through the first departure from deceleration, a stop or sample 3800 for a 903 then 1034 push sharing a point. None appeared.

## What can still change after 3607?

[Controller tests](controls.py) compare position, velocity, signed speed, facing, action, floor, the first-person input bit, the C-up request and camera mode. Camera yaw itself can differ. The tests start at the reset update, include every later update through the first turn and compare against the corresponding ordinary prefix.

* **Reset input.** With inherited A on the original line, all 65,311 unbuttoned stick positions outside the dead zone gave the same measured movement on 3608. The other 225 entered actual first person and stopped. All 65,536 sticks at 3609 and again at 3614 gave the corresponding reference movement.
* **Single updates.** At each update test every subset of B, Z, L, R and the four C buttons, with centered stick and two opposite corners. Use A up, inherited A held, and inherited A released at that update. Counts include repeated reference inputs. The original line gave 68,352 matches and 768 stops. The alternate gave 70,656 matches and 768 stops. Only the centered reset stopped. On the original 3614 test the camera yaw took four values while the movement stayed identical.
* **Sequences.** On each line, 2,304 runs combine held, pulsed or complementary button masks with alternating stick corners, starting on 3608. All matched on every update through the turn.
* **Pause.** Press Start on each possible moving update before the turn, try menu directions and resume with Start. The course options require a pause-exit action flag that deceleration lacks. All 58 original and 60 alternate trials preserved the compared movement through the turn when aligned by gameplay update.

The original line stays at X −5900.721680 from 3608 through 3636. Its turn on 1135 eventually leads to [1186 in the wrong direction](../rear-walk/README.md#timing-and-returns). The alternate gets a different turn by changing where Mario is pushed at the mouth. No sampled button sequence supplies mid-chute steering.

## What Rocq checks

On a different rear return, [grounded controller tests and the input proofs](flags.md#grounded-steering-after-the-982-charge) give steering on the first slide update with both bits set. A moving punch can also clear the request at −347.983856. Neither result changes the uninterrupted sidestep trials below.

[FastReset.v](../../proofs/FastReset.v) is part of [pss_speed_boundary](../../proofs/MainTheorem.v). It checks the generated JP and US input code for the camera mask 0x2000 and action eligibility bit 26 guarding the operation that sets input bit 0x10. This part checks source syntax.

The proof then uses CompCert's Clight small-step semantics on the **actual generated deceleration bodies**. Start after the floor-class query, with the Mario pointer in its parameter, the input field at offset 2 and a successful unsigned 16-bit load whose value has bit 0x10 set. The remaining input bits are arbitrary. The proof reads the field, takes the false branch of the negated test, and reaches the call to update deceleration speed with unchanged memory. It checks that the skipped branch includes the slide check, jump from landing, attack check, walking and crouch slide. Only the input temporary is set along this execution. The call itself and later movement are outside this result.

[The slide camera](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/camera.c#L2533-L2543) sets the request on a fresh C-up press. [Mario's input logic](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1385-L1390) keeps honoring it on eligible actions. In these moving trials the game stays in slide camera mode 9. The [ordinary first-person exit buttons](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/camera.c#L2789-L2795) concern mode 6. Releasing C-up alone leaves the request set. An [eligible wall result or ground exit](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1116) can still change movement. **Correction on persistence.** The request survives to the first bend in these moving trials. [It clears on freefall at 3689](flags.md) on the ordinary line. Centering the stick on 3608 also permits an early exit at zero speed. [CameraRequest.v](../../proofs/CameraRequest.v) characterizes uninterrupted persistence for histories of direct writes. [FlagPoll.v](../../proofs/FlagPoll.v) executes the request check for every action and input word. The connection from every possible controller history to those writes and actions before the bend is still open.

## How much freedom does changing X buy?

[Static enumeration](straight.cpp) · [Six intervals](straight.csv). The local [ground model](../late-1042/search/motion.h) starts immediately before the 3608 movement with yaw zero, speed −383.783966, Y −4587, Z 6475. It grants every binary32 X from −7536 through −5178 in steps of 1/2048. Those 4,829,185 points include many positions that the controller prefix cannot produce. Retain a straight −376.783966 at 3614 within X [−6869, −5845], Y above −4600 and Z at most 4067.

| First turning wall | Sample | Count | Resulting yaw | Next turning wall |
| --- | ---: | ---: | ---: | ---: |
| 1136 | 3635 | 366,589 | +15514 | 1009 |
| 1136 | 3636 | 54,304 | +15514 | 1008 |
| 1135 | 3637 | 397,407 | +15514 | 1007 |
| 1139 | 3638 | 23,488 | +6614 | 1063 |

Of 841,788 retained returns, none reported a sign-changing turn on 1189 or even both T11 walls in the same update before leaving the model or reaching 3691. The 1135 and 1136 cases eventually leave the ground model. No airborne continuation is covered. The earlier 1136 cases require rear X at most −6741.000488, over 840 units west of the leftmost controller result on the fixed 3606 approach. They preserve the same first yaw as 1135. The 1139 cases reach at most X −2517.178955 through 3684. This is a finite static check outside Rocq, conditional on the fixed departure, crossing and movement model.

## Decision

[The early freefall check](early-ground.md) found a continuous road underneath the observed straight lane. On the 26 surveyed road faces, a quarter step with nonincreasing Z can lose at most 28.53 units of exact height. Leaving the road near the 1129 and 1136 corner would take a different approach. The modeled exits there send Mario west.

For this fast setup, further stick changes during uninterrupted deceleration have little promise. A change of action or terrain outcome would need to intervene. An independent lead with enough speed on the upper road is the [1192 route](../bypass-1192/README.md). It has −318.163 but only 32.642 units of westward motion. The question there is whether a late turn can point Mario west near 1038 without sending him back toward 1041.

## Reproduction

Use the [guide's PowerShell variables](../../docs/guide.md) from the workspace root.

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/controls.py" $movie --sweep
& $python -B "$study/controls.py" $movie --alternate --sweep
& $python -B "$study/lines.py" $movie
& $python -B "$study/flags.py" $movie --sweep
& $python -B "$study/moving_flags.py" $movie
```

For the static calculation, use the existing [surface dump](../late-1042/search/README.md) in Ubuntu-24.04 from the workspace root.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include "$study/straight.cpp" -o "$out/fast-straight"
(cd "$out" && OMP_NUM_THREADS=5 ./fast-straight > fast-straight.csv)
diff --strip-trailing-cr "$study/straight.csv" "$out/fast-straight.csv"
```

Run the [project build and discipline audit](../../docs/guide.md#checking-the-speed-proof) in Ubuntu for the proof. Keep binaries, geometry and movie data local.

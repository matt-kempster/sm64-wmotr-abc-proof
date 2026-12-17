# Aiming during the rear walk

JP controller input can produce a high-speed backward walk in **all 4,096 sine-table directions** after the floor 982 charge. The main obstacle is carrying the chosen angle out of the room. The first-person transition can restore a wall angle, and collision can cancel most of the displacement even with a large signed speed.

## What can be aimed

These trials use the [ordinary PSS entry](../../docs/guide.md) after a prepared castle approach, the floor 982 movie prefix to sample 3584 and [fast44](../air-1044/starts.py) through 3606. At 3606 Mario is landing at −384.883972 facing −32768. All sample labels denote the end of an update. The scripts change controller inputs only inside PSS. Branches reuse checkpoints reached by those inputs.

[aim-control.py](aim-control.py) reads the camera yaw and picks a stick from the [rear walk](../rear-walk/walk.py) angle table. In `update_walking_speed` the face angle moves toward the intended direction by at most 2048 units (11.25°) a step. Aiming 8192 units away saturates this turn. We vary how many steps turn each way, adjust the first step when necessary, then choose a final stick and tap C-up. The next input is (0, −120), then centered. One successful walking witness per 16-integer yaw bin gives the following results.

| Observation | Witnesses | Distinct facing bins | Exact original face retained | Signed speed range |
| --- | ---: | ---: | ---: | --- |
| Final walk | 4096 | 4096 | 4096 | −383.783966 to −361.783844 |
| Next update, first-person deceleration below −310 | 3360 | 430 | 426 | −382.783966 to −361.883850 |
| Road mouth in continuing fast deceleration | 484 | 129 | 128 | −376.783966 to −361.883850 |

The mouth check takes the first Z ≤ 4067 with X in [−6869, −5845] and Y > −4600, within 26 updates after C-up. A crossing outside those bounds ends the test. Two final walking updates had zero net horizontal displacement. Among the 3360 fast decelerations, 2934 changed face yaw to 0 (984), −16384 (938), +16384 (628) or −32768 (384). The remaining 736 walks gave 524 slower decelerations, 210 fast freefalls and two fast butt slides.

We also targeted 18 individual integer facings and reached all 18 walking. The −6514 case kept its exact yaw to the mouth. Six extra west-lip setups carried **−7554, −6858, −6650, −7020, −6944 and −7617** unchanged to the mouth at −361.883850 on 3627. For instance, −6650 goes from X −6867.208, Z 4135.919 on 3626 to approximately X −6652, Z 3846. This is still far from the [prepared 1194 approach](../bypass-1192/early1194.md). These 24 supplementary tests are outside the table. The recorded pads excluding A, action and state, low 16 bits of the action argument, floor, first-person input bit, position, speed, yaw and final walk displacement agreed in separate inherited-A and A-up runs.

**Travel versus facing matters.** At negative speed add 32768 to facing and wrap to a signed 16-bit angle to get nominal travel yaw. To travel at −14033, Mario can face +18735 at −376.083923 on 3614 at X −7536, Z 6516.763. The sine table drops four low bits, giving an effective −14048. Wall correction further affects actual displacement. On 3615 C-up deceleration replaces the facing with −16384 at −375.083923. Facing −14033 at negative speed instead points the nominal motion eastward.

## Why the turn can disappear

In [mario_actions_moving.c](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c), `push_or_sidle_wall` can store the wall direction plus 32768 in `actionArg` with state 1. `begin_braking_action` restores it. The common exits in `mario.c` can resume walking without copying intended yaw. Idle has a direct assignment in `check_common_idle_cancels`, but reaching idle with the charge intact is a separate requirement. The direct assignment in `begin_walking_action` is used by turning around, which ordinarily requires positive speed of at least 16 to enter from walking. Neither gives a demonstrated arbitrary one-update turn at high negative speed.

[aim-control-attack.py](aim-control-attack.py) holds the stick sequence fixed across button changes. At sample 3623 Mario faces exactly −14033, walking at −366.183868 against X −5178 with a stored +16384 wall angle.

* C-up on 3623 restores +16384 on 3624 at −365.183868 and Mario stops by 3634.
* Waiting until 3624 and using B+C-up with stick (−62, 93) and inherited A gives a jump kick at −365.333740. The camera request clears by 3625. Mario keeps −14033 through landing on 3634 at −356.821472 and through 3637, still against X −5178 at Z 5227.803. A up gives a moving punch at −358.183868 and −254.183868 by 3637.
* Z+C-up on 3624 stops the charge immediately. Continuing to steer without those buttons reaches floor 778 walking at −354.083801 facing +8495 on 3634, then butt slides at −94.783104 on 3637.

These finite controller tests are outside the [flag proofs](flags.md). A [follow-up test](../../docs/heading-control.md) reaches all 65,536 integer facings and checks actual travel separately. Other ways to preserve a heading to the road and a controller connection to nim’s T11 and Kieran’s finish remain open.

## Reproduction

Use the [guide](../../docs/guide.md) PowerShell variables from the workspace.

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/aim-control.py" $movie
& $python -B "$study/aim-control.py" $movie --travel -14033 --sign -1
& $python -B "$study/aim-control.py" $movie --facing -6650 --stage mouth
& $python -B "$study/aim-control.py" $movie --travel -14033 --stage turn --sign 1
& $python -B "$study/aim-control-attack.py" $movie
```

Lookup prints raw pads after 3606 with A omitted, signed speed, position and wrapped angular error. It ranks candidates above 310 magnitude by angular error, then speed magnitude, then shortest input. A nonzero error indicates the closest sampled result. Stages are `walk` (default), `lock`, `mouth` and `turn`. The last checks sign changes during up to 100 neutral deceleration steps after a qualifying mouth crossing. Speed sign defaults to positive on turns and negative elsewhere. Use `--a-up` for a lookup without inherited A.

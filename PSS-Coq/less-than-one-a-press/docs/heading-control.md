# Aiming a charged walk in Princess’s Secret Slide

**The controller can select every one of Mario’s 65,536 integer facing angles after the floor 982 charge.** In separate JP replays with A inherited and A up, he is still walking at −383.783966 to −351.883789 when the chosen angle appears. The input sequence, ending position and sample depend on the angle. The wall can absorb part or all of the movement. Carrying that angle into 1044 or nim’s T11 remains open.

## Ask for an angle

Use the [guide variables](guide.md) from the workspace. The first command targets the signed direction of the [1044 approach](../instrumentation/bypass-1192/rail1181.md) while walking backward. The second prints a controller approach that actually carries −6650 facing through the mouth. The third repeats the complete exact facing test.

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/aim-fine.py" $movie --facing 12878 --compare
& $python -B "$study/aim-control.py" $movie --facing -6650 --stage mouth
& $python -B "$study/aim-fine.py" $movie --compare
```

The scripts take the ordinary PSS window warp from a prepared castle approach. They use Kieran’s opening, the recorded [floor 982 inputs](../instrumentation/east-charge/verify.py) through 3584 and [fast44](../instrumentation/air-1044/starts.py) through 3606. At that point Mario is landing at −384.883972 facing −32768. All later changes use controller pads. Sample numbers are completed updates. Each replay has either A held throughout or A up throughout. The sticks use signed raw bytes as in a TAS movie. There is no claim that a stock physical stick can reproduce all these pairs.

## Why every facing is possible here

[Input processing](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/game_init.c#L425) removes the per-axis dead zone and limits stick length. [Mario’s joystick code](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario.c#L1293-L1309) adds camera yaw to the game’s arctangent of the adjusted stick. With zero magnitude he keeps his current facing as the intended yaw. The [stick table](../instrumentation/rear-walk/walk.py) gives 7,784 distinct nonzero stick directions before camera rotation.

In the ordinary [walking update](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L434-L465), take the shortest signed difference between intended and current yaw. Clamp that difference to ±2048, then add it to the old facing. One update turns at most 11.25°. On this flat backward walk, speed moves toward zero by about 1.1 per update. The +48 walking limit only takes effect on the positive side. In particular, Mario has time for a long sequence of turns.

[aim-fine.py](../instrumentation/fast-reset/aim-fine.py) changes the first walking stick, turns hard in one direction and can reverse that turn once. At each point it checks the camera and tries final sticks for missing angles within the turn limit, including both saturated turns. It saves an angle only after the game actually returns walking with that exact 16-bit facing and speed below −350. A C-up tap on that last stick permits a separate check of what happens next. After 751 prefix trials it had one witness for every integer yaw, ending on samples 3607–3636. All chosen sticks, speeds, positions and zero-displacement classifications matched with A up. This finite JP result is outside Rocq.

## From facing to motion

The table index uses the upper 12 bits of yaw. For ordinary signed forward movement, add 32768 to the facing if speed is negative, then wrap to a signed 16-bit angle. Keep the low four bits for later wall turns. Slide velocity, lateral air control and wall pushes can all change the final displacement.

For example, ask for travel yaw −19890. With **negative** speed use facing +12878. On sample 3616 the lookup gives speed −373.883911 and X −7536. The nominal velocity has a large westward component. The actual change is **0 in X and −123.794922 in Z**. On the next poll with (0, −120), facing resets to −16384, speed becomes −372.883911 and X increases to −7163.115234. The same numerical facing as the successful **positive** speed approach, −19890, instead takes this backward walker east by 346.566406 on 3622.

In the all-angle test 39 selected witnesses had zero net horizontal displacement on the final walk. Even nonzero displacement can be entirely along the wall. The [separate test of 4,096 bins](../instrumentation/fast-reset/aim-control.md) found 426 of its chosen walkers retained their exact facing into fast first-person deceleration. Only 128 kept it through the mouth in that experiment. Other input sequences can retain more angles. In particular, −7554, −6858, −6650, −7020, −6944 and −7617 all reach the mouth at −361.883850 with tailored first sticks. Those samples are far from where the same headings are useful on the uphill return.

A stricter [displacement test](../instrumentation/fast-reset/aim-clear.py) used 128 approach choices, with 76,331 final-stick trials per A history. It required actual XZ movement to agree with signed speed times the game’s facing vector within 0.02 units, at speed below −350. This intentionally strict test counts a reduced slope displacement as a mismatch too. It tries a representative per available bin per prefix plus nine exact angles, skipping predicted endpoints outside X [−7536.1, −5177.9] or Z > 6517. The two A histories gave identical witnesses.

| Requirement | Distinct facing bins found |
| --- | ---: |
| Full final walk displacement within tolerance | 177 |
| Also keep that facing at speed below −350 on the next first-person deceleration update | 1 |
| Also get the full displacement again on that update | 0 |

These are counts found by this filtered search. They are not upper bounds on other inputs. To repeat, run `& $python -B "$study/aim-clear.py" $movie --compare`.

## Which actions can change direction?

| Action or transition | Effect of the controller | Constraint on the charged route |
| --- | --- | --- |
| [Idle to walking](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_stationary.c#L34-L49) | With earlier exits clear, the stick assigns intended yaw directly. | Getting to idle with a useful charged speed has no demonstrated setup here. |
| [Turnaround](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L970-L1010) | The walking helper copies intended yaw on the turnaround exits that call it. | Ordinary walking enters the turnaround at positive speed ≥16. Those exits give 8 or negate a small positive speed. |
| [Wall sidestep and C-up](../instrumentation/fast-reset/aim-control.md#why-the-turn-can-disappear) | An earlier stick changes which wall is touched. Sidestepping can store the wall angle plus 32768. Braking can restore that saved value. | Check action state and argument on the last walking update. The apparent perfect angle can last one poll. |
| [First-person deceleration](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1072-L1115) | While input bit 16 is set, the action skips ordinary walking, sliding and attack choices. On a very slippery wall hit it can reflect. | The [reflection](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_step.c#L89-L105) uses twice the wall yaw minus the old facing and negates speed. For a fixed wall use the same formula backward to request the incoming yaw. The parity of facing survives. |
| [Jump kick or ordinary freefall](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L216-L249) | In still air, forward input contributes up to 1.5 and sideways input up to 10. This steering routine does not turn the facing. | Enter the action already aimed. At 323 forward speed the sideways term deflects the velocity by at most about 1.8° before collision. It is recomputed each update. |
| [Butt slide in air](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_airborne.c#L186-L214) | The stick changes facing itself by up to 512 yaw units, about 2.81° per update. | This requires the turning air action. Dropping from deceleration at 1181 produces ordinary freefall. |
| [Ground slide](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L179-L275) | Side input rotates the stored slide vector. The code uses the new X component when adjusting Z. Facing can lag the resulting motion. | The first high-speed movement can occur before the stored vector is scaled to 100. Check the next two updates. [Delayed C-up or B during braking](../instrumentation/fast-reset/flags.md#grounded-steering-after-the-982-charge) can give steering on the first. |

## Preserving a heading over the lip

[Matched jump kicks](../instrumentation/fast-reset/aim-kick.md) show a way to keep the angle past the reset. With inherited A, B and C-up together take −6144 facing through the mouth at −362.283 and onto floor 782 at −360.582. With C-up alone Mario reaches −8192 facing and retains speed longer. In 291 fast airborne crossings a fresh C-up tap on landing never prevented the subsequent butt slide. In 109 other kicks Mario kept the desired westward travel yaw through landing but failed to reach the mouth.

The same issue arises on [the exact 1518 landing](../instrumentation/bypass-1192/air1181.md). The [landing code](https://github.com/n64decomp/sm64/blob/9921382a68bb0c865e5e45eb594d9c64db59b1af/src/game/mario_actions_moving.c#L1758-L1789) checks sliding before first-person input. On slide terrain the above-slide bit suffices once the steep-floor guard is clear.

**[Aiming after landing on the flat side works](../instrumentation/fast-reset/lip-walk.md).** Land on 1790, center the stick for three updates, then use C-up with (83, −64) on the fourth. On the [exact input sequence](../instrumentation/fast-reset/lip-1189.csv) the walk changes facing from −1058 to −1725 and Mario keeps that angle onto 778 at −354.725. The ordinary locked return reaches the exact 6249 position at +286.725 yaw −10503. A separate first walking aim of −1637 produces the desired −14033 six updates after 1189, too far uphill.

**[The extra walking turn can work without the kick](../instrumentation/fast-reset/earlier-kick.md).** Aiming at −1884 keeps −359.684 through the mouth with either A history. The first-person input then locks in the chosen heading until the next turn. The faster −1637 and −1725 examples hit 1062 instead of 1061. The [angle proof](../instrumentation/fast-reset/lip-turns.md#what-rocq-rules-out) shows why retaining 1014 and the next four reflections cannot produce the −14033 finish. The [1190 pickup test](../instrumentation/fast-reset/lip-turns.md#a-second-position-with-a-verified-pickup) changes speed and facing at an actual controller position.

**[Brief airborne steering](../instrumentation/fast-reset/earlier-kick.md#steering-in-midair-at-the-mouth).** Kicking on 3624 at yaw −2048 crosses the mouth at −359.373 in midair. Changing the next stick varies landing X velocity from +62.740 to +76.616 while keeping all three landing speed magnitudes above 358. The next two updates give a butt slide below 310 in 6,912 comparisons.

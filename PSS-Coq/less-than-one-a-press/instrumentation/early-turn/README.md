# Turning at the front of the box platform from floor 982

**Mario can reverse 1,204 units closer to the chute.** He starts moving uphill on the same update as the back-wall return and crosses the mouth three updates earlier. Steering across the room costs 21.61 speed before the landing. The shorter trip saves three, leaving **18.61 less speed at the mouth**. Neither line reaches nim’s T11 overlap. Kieran made the high-speed and T11 recordings.

Both turns use the [normal-entry floor 982 charge](../east-charge/README.md) through sample 3584, with signed speed −401.120728. The castle window supplies the ordinary slide spawn. Only controller inputs change inside PSS. Samples use the released-A movie numbering, with the inherited-A sequence aligned as in the charge replay.

| Event | Platform front (`edge`) | Back wall (`rear`) |
| --- | ---: | ---: |
| Floor landing, 3603 | −363.268463 | −384.881805 |
| Walking into the wall, 3607 | Z = 5271, wall 1646 | Z = 6475, wall 735 |
| First uphill movement, 3608 | −361.168457 | −382.781799 |
| Chute mouth, Z ≤ 4067 | 3611 at **−358.168457** | 3614 at **−376.781799** |
| First bend, Z ≤ −1778 | 3628 at −341.168457 | 3630 at −360.781799 |

The rear comparison uses a slightly straighter flight than the original 982 return, which crossed the mouth at −376.672058. All speeds are signed forward speed. Mario faces yaw zero on the first uphill movement and travels toward −Z.

## How to reproduce the front turn

Use the `front` rows of [inputs.csv](inputs.csv) from 3585 and replace the stick on 3603 with **(91, 37)** for `edge`. Buttons are decimal. Leave A as it was at entry. After the final listed input, center the stick and release all other buttons.

1. The first stick (−88, −125) leaves wall 768 with Z velocity +400.005005. Steer west through the flight. On 3590 wall 770 pushes X from −5795.029 to −5895. The next 13 inputs carry Mario past the east corner of the platform.
2. The third air quarter-step of 3603 attempts Z = 5320.9663. Wall 1646 pushes it to 5271 and Mario lands on the finish-room floor at Y = −4587. He is against the platform, 103 below its top.
3. Center the stick on 3604–3606. The landing preserves the sideways velocity. On the first quarter-step of 3604, X reaches **−6023.00390625**. That clears the side wall at X = −5973 by just over its 50-unit radius.
4. Use C-up with (0, −120) on 3607. Keep that stick without C-up on 3608. The [wall sidestep](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L670) saves yaw zero and [braking](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L501) restores it. The negative speed now carries Mario uphill in first-person deceleration.

**One decision tested exhaustively.** Hold everything through 3602 fixed, with A released. All 65,536 raw stick pairs without buttons end 3603 at Z = 5271. With neutral input on 3604, only 4,148 still end at 5271. The most negative landing among those is −363.268463 at (91, 37). The original `front` input (78, 32) also works. Changing just that to (77, 32) still lands against the front, but wall 1647 pushes Mario to X = −5923 on 3604. Separately, omitting C-up or moving it one update earlier or later on `front` leaves him stopped against the platform by 3611. These checks cover one landing and three timing controls.

## Could better steering save this turn?

The [arithmetic check](budget.py) gives **360.505** as a conditional upper estimate for the magnitude at the mouth. The observed 358.168 is within 2.34. Here are the restrictions behind that estimate.

- Start at X = −5741.987793 with the recorded release and keep yaw −32768 through 19 ordinary [freefall updates](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L216). The first 18 horizontal moves are complete. The last three air quarter-steps and the first neutral ground quarter-step together use the last air X velocity for one full update.
- Reaching X ≤ −6023 by that point requires over 281 units westward. The measured pushes supply 99.971. Allowing 100 from pushes and over one unit for rounding, assume at least 180 units of westward travel from the velocity components.
- For each update let `u = −vx / 10` and `v = (new magnitude − old magnitude + 2.35) / 1.5`. These are the normalized sideways input and backward acceleration at this facing. Assume each vector has length at most 1.0001. The verifier checks this and the lateral sum on the measured line. The length of their sum is at most 19 × 1.0001. Since the sum of u is at least 18, the sum of v is at most `sqrt((19 × 1.0001)² − 18²)`.
- Allow at least 5.099 lost after landing, from one flat walking update and four decelerating updates through the mouth. The resulting limit is `401.120728 − 19 × 2.35 + 1.5 × sum(v) − 5.099`. A different release yaw, more wall displacement, another corner, a different action or an earlier landing could change the estimate.

**Even a straight shortcut has a problem on the measured line.** At the end of 3611, the horizontal distance to the reference corner is 11,806.70. With one unit of deceleration per update, 25 more movements at magnitude ≥333 provide only 8,629.21 nominal units. This comparison ignores the road shape and allows the full horizontal speed on every slope. It assumes no extra net travel from pushes. The +333 example is a working speed for one prepared approach, not a minimum for every T11 entry.

## Which approach is still within reach?

For [Kieran’s state just before wall 1189](../../hsg/pre-1189/README.md), the [four relaxed road sections](../../hsg/pre-1186/budget.md) give at least **14,698.51** horizontal units to (1804.984375, −5673.717285) in X/Z, rounded to two decimals. The check substitutes this endpoint and checks the final projection again. With the entire mouth-crossing update counted, 41 updates ending at exactly 337.845001 provide 14,671.65. It takes at least 42. These screens assume uninterrupted unit deceleration through the sections with no extra net wall travel.

| Exact reference approach | Mouth magnitude needed | First bend magnitude needed |
| --- | ---: | ---: |
| Before 1189 | 378.845 | 362.845 |
| [Before 1186](../../hsg/pre-1186/budget.md) | 384.845 | 369.845 |
| [Before 1044](../../hsg/upper-alternatives/west.md) | 386.845 | 371.845 |

Even allowing an arrival faster than 337.845, the measured `rear` speed affords 39 updates and 13,953.49 nominal units. This leaves **745.02 units** unaccounted for before 1189. The `edge` line is short by 7,386.97. Passing a speed screen would still leave position, heading, action and exact timing to solve.

**Next test.** Keep the faster rear flight and look for a way to cut across a road section or gain displacement on the return. Measure the saved travel against the 745-unit deficit before optimizing the heading into 1189. A different T11 approach need not visit that point.

## Other controller returns

The [later sequence tests](../sequence-entry/README.md) reproduce the last four reflections in order at lower speed and find a separate 4.422-unit pass. The results below describe the earlier seven lines through 3690.

The [observations](observations.csv) include a separate `west` return. Wall 770 on 3630 gives **+358.881683**, with both X and Z velocity −253.768. Four updates have positive speed before wall 779 flips the sign on 3634. This improves the previous 982 westward result by about 0.110 and is 1.963 below +360.845.

Two exploratory batches tried 5,600 and 6,800 flight and turn proposals from 3584. They retained 1,906 and 4,280 distinct decelerating starts respectively, deduplicated within each batch by position, speed and facing, with signed speed ≤−310. Neutral continuations ran at most 134 updates from release, with early stops for falls or returning deep into the room, and for leaving deceleration or dropping below 230 magnitude in the monitored region. The search screened for successive pushes by 903 and 1034 at the same point within 1,200 units of the reference and found none. The verifier replays seven retained lines and checks that 903 and 1034 never occur together even in the same update through 3690.

| Line | Closest completed sample after release | 3D distance | Heading error | Signed speed |
| --- | ---: | ---: | ---: | ---: |
| Front, fastest retained landing (`edge`) | 3678 | 162.72 | 156.01° | +291.17 |
| Front, delayed turn (`short`) | 3679 | 161.26 | 156.01° | +289.82 |
| Later back-wall turn (`near`) | 3679 | **23.66** | **70.58°** | −290.68 |
| Faster pass (`fast`) | 3675 | 48.01 | 154.95° | +311.98 |

Distance uses (997.484497, −2369.03833, −5618.12109). Heading error uses actual X/Z velocity against (−324.573, +78.1337). The nearest pass hits 1038 and 1037 with velocity (−29.82, +289.14). It does not enter the overlap. These are full-update distances through 3690, not quarter-step minima. The exploratory search was sampled. The verifier checks the saved lines and the optional single-input sweep.

## Replaying the checks

Use the [guide](../../docs/guide.md) and [verify.py](verify.py). The verifier uses the first 482 inputs of Kieran’s high-speed opening and the [east charge](../east-charge/verify.py) through 3584. All seven lines replay in Wafel JP with A released or continuously inherited. They agree at the saved checkpoints with no new A press. Run `budget.py` for the separate conditional arithmetic checks.

For the optional stock US comparison, use the released-A prefix through 3584, the indicated line through its last input, then neutral through 3690. Preserve the paired castle state. Use the [observer](../../hsg/observe-hsg.lua) and pass the directory of `edge-us.csv`, `front-us.csv`, `rear-us.csv`, `near-us.csv` and `west-us.csv` as `--stock`. All five matched position, velocity, signed speed, facing and action from 35 through 3690 inclusive, 3,656 comparisons per line. The movies, paired states and full logs stay local. These are controller replays and conditional arithmetic checks. They leave the global maximum, other turns and the controller-only box-star route open.

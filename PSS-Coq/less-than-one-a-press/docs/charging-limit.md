# From a lower rail return to the next ground release

[ChargeLimit.v](../proofs/ChargeLimit.v) bounds one step of the ordinary charging loop. It uses the air return against the lower front wall, then the ground slide that can send Mario back off the edge. The new argument allows the stick to change the direction of travel. The previous [speed calculation](speed.md) bounded X after steering. This one limits sideways speed at the **preceding air return**, with no such restriction at release.

| Floor | If returning with at most 1 sideways | If returning with at most 10 sideways |
| --- | ---: | ---: |
| 982 | magnitude < 401.126 | magnitude < 401.250 |
| 1131 | magnitude < 401.406 | magnitude < 401.530 |

On the [982 controller route](../instrumentation/east-charge/README.md), the air return at sample 3583 has X velocity −0.184067 and Z velocity +400.000214. The next ground departure is −401.120728. The first column leaves less than 0.0053 speed above this observed result, **provided the rest of the conditions below hold**. A faster history with different air velocity, wall contacts or actions remains possible.

## Conditions and argument

1. The input to steering uses the returning horizontal slide components. The inward Z component is nonnegative and the air quarter-step from Z = −1828 passes the undisturbed radius-50 front-plane test. [AxisSpeed.v](../proofs/AxisSpeed.v) caps that component at 400.000244140625. With the stated X limits the rounded old speed is at most 400.002 or 400.126 respectively.
2. The positive-speed renormalization branch runs. Its two rotated components are arbitrary finite binary32 values in [−512, 512], and their rounded length before renormalization is at least 300. Both are restrictions on the intermediate steering result. No bound on stick angle is needed. The proof tracks binary32 multiply and divide roundoff through the game's old-speed to new-speed ratio. A projection on any unit direction is at most the old speed plus 0.0014 after renormalization.
3. The acceleration is 10, with ordinary correctly rounded square roots. Both generated maps give a rounded slope boost of 1.1214704513549805 on 982 and 1.4012815952301025 on 1131. The supplied sine and cosine are finite and their squared sum is at most 1.0001. The loss factor is finite and between zero and one. The theorem permits arbitrary such inputs. It does not prove the trigonometric table bound or the loss-factor range for every game state.
4. The resulting magnitude uses the game's square root of the sum of rounded squares before late clamping. The cap applies to either sign. It bounds the computed speed field. It says nothing about continued contact or how much of this motion survives a collision.

The source checks locate the speed assignments, the slope magnitude, the multiplications, the division and the component updates in both US and JP Clight. The hypotheses describe the data passed between those operations. Establishing that the conditions hold on every reachable charging cycle remains open. The positive arithmetic control uses a unit direction along +Z, zero sideways velocity, maximum passing inward air velocity and a loss factor of one. It produces 401.121735 for the 982 calculation. That relaxed input is not a controller witness.

## The other five, shorter ground tests

For the four upper sites and 981, staying within the existing [short ground-step limits](speed.md) at magnitude **309 or more requires over 234 sideways speed**. This additional result uses the sign of travel for each section and its computed ground Z limit. It drops both air-return restrictions. An approach that crosses the specified side's leading Z or takes other wall pushes could evade the test.

## Can more sideways motion help on 982?

The [steering theorem](../instrumentation/oblique-limit/README.md) follows the usual westward return and eastward departure. With returning X from −28 through 0, the ordinary front test, high-speed ground slide, the stated stick and slope bounds and positive outgoing X, the next magnitude is below 401.126. At X ≤ −8.45 it is below **400.52**. The stick must turn Mario back toward the edge, sacrificing more speed to friction than the lateral motion adds. The verifier checks 372 high-speed instances on the released-A east charge.

[Changing several inputs](../instrumentation/oblique-982/README.md) produces a different return with **positive** X. The ordinary westward bound does not cover it. The delayed landing at 3586 has +8.454833 sideways speed. The best freefall release is −399.817322 over all 65,536 ordinary stick pairs, so this example misses the [conditional 1042 exit requirement](transport-1042.md#how-different-would-the-last-return-on-982-have-to-be).

The [two-air-update theorem](../instrumentation/delayed-limit/README.md) covers that positive-X example. With initial signed speed from −401.126 to −300, two ordinary backward freefall updates and the specified landing slide, the next release is **below 400.678** in magnitude. The second air input replaces the first sideways term. The proof permits maximal forward and sideways control simultaneously and still falls short of the earlier 401.214 requirement. The normal and delayed results both leave other actions and collision sequences open.

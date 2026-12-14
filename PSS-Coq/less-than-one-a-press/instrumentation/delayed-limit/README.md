# Two air updates before a 982 landing

**The extra air update makes the 1042 exit speed unattainable on this branch.** In the [delayed controller route](../oblique-982/README.md), Mario returns with +8.454833 of X velocity, then leaves at −399.817322. The [Rocq theorem](../../proofs/Delayed982.v) bounds the next release magnitude below **400.678** under the conditions below. That leaves more than 0.536 speed units to the [conditional minimum for the known 1042 exit](../../docs/transport-1042.md#how-different-would-the-last-return-on-982-have-to-be).

## What the extra update costs

Each ordinary backward air update reduces signed speed magnitude by at least 0.8497, including rounding. The forward-speed field is carried between air updates. The sideways term resets each update. It can still help Mario reach 982, but only the second term contributes directly to horizontal speed on landing.

Starting at a speed magnitude of at most 401.126, two such updates leave longitudinal magnitude at most 399.427. Even allowing maximum sideways control independently of the forward control, the rounded horizontal length on the landing is at most 399.554. The following [ordinary 982 release bound](../../docs/charging-limit.md) allows less than 1.124 more if the release reaches 300.

## Scope

The theorem uses these conditions.

- A backward freefall departure at signed speed in [−401.126, −300]. This can be supplied as a hypothesis. A separate implication takes it from the preceding [westward landing and eastward slide](../oblique-limit/README.md) at a release magnitude of at least 300.
- Two successive updates on the ordinary backward branch of `update_air_without_turn`, with no horizontal wind or other change to forward velocity between them. The approach adds the binary32 value of 0.35, steering adds the scaled longitudinal control times 1.5, and the backward branch adds 2. Each normalized control component after multiplication by its trigonometric factor is in [−1, 1]. Zero control covers neutral stick.
- The horizontal velocity passed to the landing slide equals the second air result. Use a facing basis (u, w) and a perpendicular basis (w, −u), with each coordinate in [−1, 1] and u² + w² ≤ 1.000001. The scaled sideways factor is multiplied by 10.
- The following slide uses the ordinary 982 renormalization, slope and loss conditions in `ChargeLimit.regular`. Its two rotated components can be chosen independently within those conditions. Either sign of landing X is allowed.

The proof locates the air speed, drag and component operations in generated US and JP Clight and checks the increment in `approach_f32`. These syntax checks and the conditional binary32 argument do not establish the selected branch or landing for arbitrary inputs. Other actions, starting speeds and routes with extra movement or cheaper 1042 targets remain open.

## Replay

The [JP verifier](verify.py) uses the first 3,587 inputs of the delayed route with A released and with A inherited. It checks the preceding westward return on 3583, the −401.022705 release on 3584, ordinary air updates on 3585 and 3586, and the −399.817322 release on 3587. It reproduces both horizontal components and signed speeds and checks the numerical assumptions. The rounded length on the landing is 398.696442. nim identified T11. Kieran developed the reference recordings used in this work.

Run with the [guide's PowerShell variables](../../docs/guide.md).

```powershell
& $python -B "$pss/instrumentation/delayed-limit/verify.py" $movie
```

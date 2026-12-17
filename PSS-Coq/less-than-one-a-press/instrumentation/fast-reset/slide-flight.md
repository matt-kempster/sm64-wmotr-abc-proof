# First butt slide through the west gap

**An airborne butt slide through 1136 keeps over 317 speed for one more update with a supplied facing. The next wall forces knockback, then speed falls to 16.** No tested controller-only braking line achieves the flight. The [known controller flights](west-gap.md) at this gap use ordinary freefall, which responds differently to the wall. nim identified T11 and Kieran developed the reference recordings.

## JP comparison at the real braking position

Use the [earlier crossing](slide-corner.md#which-changes-were-tested) from the floor 982 charge. On 3660 Mario is braking at X −6551.490234, Y −3762.901855, Z −3623.486816, speed −322.186768 and facing +1507. On 3661 use B with (94, −58) and then center. The [JP replay](slide-flight.py) tests inherited A first and A up separately. Neither has a fresh A press in PSS.

| Sample | Original controller line | Supply only facing +8832 after 3660 |
| --- | --- | --- |
| 3661 | Butt slide on 1414, horizontal speed 90 despite signed speed −317.704 | Butt-slide air over 1653, horizontal speed 319.654 |
| 3662 | Butt slide, 88.773 | Walls 942 and 943, backward air knockback, 317.304 |
| 3663 | | Backward air knockback, 16 |

The flight carries Mario west to X −6919 and Z −4037, farther from T11. On the prepared branch, **all 65,536 raw sticks without extra buttons on 3662** hit 942 then 943, enter backward air knockback, and give −16 after neutral on 3663. This holds in both A histories. The [airborne action](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L1453-L1459) selects knockback on a wall hit.

A second test supplies facings +1504 through +14192 in steps of 16. For each it tries B with 16 equally spaced directions of radius 110 rounded to raw sticks relative to the facing and camera. **938 of 12,704** trials per A history leave in butt-slide air. The first sampled success is +6112 with (80, 76). All 938 enter knockback on neutral and reach −16 the next update. The +8832 example has the largest sampled horizontal magnitude one update after launch. This sweep changes facing only at the indicated checkpoint, without establishing access or minimizing the facing change.

## Can an earlier braking angle deliver the launch?

The [static model](slide-flight.cpp) grants a braking start in the chute. It matches the late [east brake](east-brake.py) position, speed and floor at 3659 from its 3636 start. The independent grid uses X from −6819 to −5895 by 33, Z from 3700 to 4050 by 25, signed speed −325 through −385 by magnitude steps of 10 and yaw −8000 through +7936 by 64. It sets height from the static floor. Continue braking until a non-glancing last wall, unsupported step, magnitude below 275 or 48 updates. From each braking state with Z below −2950 also try the first slide update using centered input and 16 full intended directions. These are idealized stick directions and granted initial states. The model assumes very slippery motion and uses the [local road model](../late-1042/search/README.md) without executing actions, ceilings, dynamic objects or camera logic.

| Initial yaw | Starts | First slide tests | Air exits |
| --- | ---: | ---: | ---: |
| Negative | 380,625 | 22,313,027 | 0 |
| Zero or positive | 380,625 | 5,423,986 | 0 |

On the west side (raw X < −6300), the greatest initial yaw at a first crossing of Z −3761 was +2496. The closest first raw crossing was X −6560.589844, **3.410156 east** of the vertex even from a supplied −385 start. A different starting position or angle outside this grid remains open. A better target for high-speed butt-slide air would have room past the edge without the immediate outer wall.

## Reproduction

Use the [guide variables](../../docs/guide.md) at the workspace root. Omit `--sweep` for just the two example lines in both A histories.

```powershell
& $python -B "$pss/instrumentation/fast-reset/slide-flight.py" build/pss-tyler/into1044/fast44.m64 --sweep
```

In Ubuntu-24.04 with the [surface dump](../late-1042/search/README.md#local-inputs), run

```bash
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$study/slide-flight.cpp" -o "$out/slide-flight"
(cd "$out" && ./slide-flight)
```

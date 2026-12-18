# Can the walls supply the 1508 turn?

**The exact order 997 → 1198 → 1191 → 1189 misses the target heading at every initial facing.** Moving the approach alone cannot fix this while all four turns are ordinary sign-changing deceleration reflections with no other change of facing. The [controller arrival on floor 1508](steering-window.md#the-1508-alternative-from-an-actual-controller-position) came after the third turn. The following supplied yaw −7408 breaks this constraint.

These are finite calculator and static ground checks, separate from JP controller replays and Rocq. They do not exclude a different T11 exit, an action transition, another wall order or another source of speed.

## What facing can the four walls produce?

The [calculator check](after1198.cjs) reads the offline wall table. For normal yaw n and incoming facing a, reject the contact as glancing if the magnitude of the signed 16-bit difference lies in [10922, 21845]. Otherwise the outgoing facing is 2n − a wrapped to signed 16 bits. Each turn reverses signed speed. This check exhausts all 65,536 initial facings independently of position and speed. Ranges below are inclusive.

| Consecutive turns | Possible final facing, ignoring position |
| --- | --- |
| 1198 → 1191 → 1189 | −13264…−4594 or +19503…+28175 |
| 997 → 1198 → 1191 → 1189 | −11424…−4594 or +21345…+28175 |

Neither range includes −14592…−13984. The same angular check applies to the parallel partners 1197, 1192 and 1190 in place of 1198, 1191 and 1189 respectively. Position checks below use the stated individual wall boxes.

For example, targeting −14242 on 1189 requires −7408 after 1191 and −4862 after 1198. The normal of 1198 is +7037. The magnitude of the difference is 11899, inside the glancing range. The reflection formula preserves that magnitude, so 1198 cannot produce this outgoing facing by the required sign-changing turn.

## Why the observed line continues toward increasing Z

Start with both speed signs and all facings into 997. Keep the 36,316 sign and heading combinations satisfying all three turn guards through 1191. Then apply the calculator's [directional transfer](../../docs/wall-search.js) to the two gaps. Use each wall's XZ bounds padded by 100. Each leg allows a scalar distance between zero and 65,536 along the signed sine-table direction, plus at most 1,000 displacement error per axis. The two legs get independent budgets and can use different points of the same intermediate rectangle. These are deliberately permissive assumptions. The test does not derive a universal correction bound.

The surviving 4,496 combinations have motion yaw +12029…+14277 before 997 and **+2539…+4787 after 1191**, adding half a turn to facing when speed is negative. Reaching a different outgoing motion yaw requires more than 1,379 correction on at least one axis of one leg in this comparison. Every survivor has both X and Z increasing and an X/Z velocity ratio above 0.2472.

For each survivor the next contact with **1189/1190, 1187/1188, 1185/1186, 1183, 1037/1042, 1041/1045 or 1044/1049** must glance under the same turn guard. A glance can still displace Mario. It cannot supply the missing facing and sign reversal.

## Static ground replays

The [ground screen](after1198.cpp) supplies exits from 997. On the radius-50 offset plane, sample integer X −1894…−1386 by 4. Solve for Z, query floor height from Y −2700, and keep floors 1400…1499. Use both speed signs with magnitude 280…400 by 4 and motion yaw +28883…+31123 by 16. Keep the mirrored incidence check at 997. No later headings are supplied. Require the first turn within 36 movements to be 1198 or 1197, then the next within 18 more to be 1191 or 1192. Inspect up to 24 movements beyond that, stopping at the next turn, pair, drop or unsupported step.

| Speed sign on leaving 997 | Starts | First turn matched | Both matched | Exact 1198 then 1191 | Drop before another turn | Next turn on 1663 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Negative | 559,488 | 402,524 | 217,520 | 67,252 | 217,516 | 4 |
| Positive | 559,488 | 402,662 | 217,658 | 67,252 | 217,652 | 6 |

None of the 435,178 matched cases turned within the next 12 movements. None touched 903, 1034 or 1038 in a radius-50 movement query before the stop. No such query hit 1189 or 1190 either. The two signs differ slightly because the signed 16-bit turn guard has asymmetric endpoints.

A positional check helps explain the rail miss. Every modeled departure in that table has X − 0.24(Z + 5900) at least 1170.55. This quantity increases along the outgoing velocity. Even allowing a cumulative error of ±100 in each axis up to a later query leaves X above 1046 when Z ≥ −5900. The 903 and 1034/1038 upper queries require X ≤ 993 and Z ≥ −5900 by their projected spans and radius. This observation assumes the stated cumulative error and unchanged direction. The static replay itself checks the wall pushes.

## Can one additional ordinary turn help?

Insert one of the 606 calculator walls into one gap of 997 → 1198 → 1191 → 1189. Work backward from all 609 desired positive-speed exit facings in −14592…−13984. Five turns require negative speed into 997. Use the same independent padded transfer tests with a tighter 200 allowance per leg per axis.

| Extra turn goes between | Walls surviving angles | Walls also surviving transfer |
| --- | ---: | --- |
| 997 and 1198 | 0 | None |
| 1198 and 1191 | 320 | 975, 976, 1189, 1190 |
| 1191 and 1189 | 56 | None. The smallest required allowance is about 378.761. |

The surviving orders still need compatible timing, contact positions and height. A second ground grid supplies positive speed 300…400 by 5 on the same 997 offset plane with X −1894…−1387 by 3 and facing +30464…+31216 by 16. Of 171,360 starts, 159,911 turn first on 1198. Of those, 26,818 turn next on 1189 and 127,326 on 1190. None of the 154,144 continues with a turn on 1191 or 1192 within 36 movements from the start. The other 5,731 take 1191 directly. The sampled grid alone does not close this order.

## Reproduce

Build the [offline calculator](../../docs/wall-orders.md) from the workspace, then run Node on `instrumentation/fast-reset/after1198.cjs` in this project. For the static screen run from the workspace in Ubuntu-24.04 with the [local JP surface table](../late-1042/search/README.md).

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/after1198
g++ -std=c++17 -ffp-contract=off -O3 -Ireference-sm64-decomp/include \
    "$f/after1198.cpp" -o build/pss-tyler/after1198/run
cd build/pss-tyler/corner-study
../after1198/run
```

# High-speed freefall from other parts of the road

**Mario leaves floor 1481 at +306.863556 with the controller, but he is 331.612 below nim’s T11 launch height and moving away.** A second departure from 1541 starts higher and can build speed in freefall. It passes the target height before reaching 306. A different path from 1192 via 1038 lands on rail 1176 with Z at the cost of its speed. None of these tests gives a controller pickup.

nim identified T11 and Kieran made the reference movies. The [JP replay](target-falls.py) uses the prepared castle approach, ordinary window warp and floor 982 charge. It checks inherited A first and A up separately, with no in-stage state changes or new A press. The two histories match at the recorded checks.

## How to get there

Use the [air-1044 templates](../air-1044/starts.py) from 3585. Replace the stick on the single indicated sample, keep the existing buttons, replace the stick on the C-up sample, then use the template’s last input and center. Rows are one-based indices into the saved air-1044 starts. The floor column gives the model’s floor immediately before the leaving quarter. All four end the drop update in JP freefall over 1653 with the request and first-person bit still set. On the first air poll the stick tests clear both bits.

| Row | Template | Changed stick | C-up stick | Floor | Freefall sample | Speed | Yaw |
| ---: | --- | --- | --- | ---: | ---: | ---: | ---: |
| 13010 | inner | 3603 (−22, 17) | (−38, −87) | 1481 | 3680 | +306.863556 | −27713 |
| 2151 | via1136 | 3603 (−12, −127) | (62, −78) | 1541 | 3687 | +303.213715 | −4196 |
| 32418 | close | 3621 (−85, 34) | (−38, −87) | 1502 | 3700 | −279.951355 | −9205 |
| 38498 | late | 3602 (111, 28) | (−120, −120) | 1220 | 3692 | −295.329620 | +24790 |

For each departure, choose each stick with axes −120, 0 or 120 for three updates, then independently choose another from the same nine. Follow until leaving freefall or 20 updates, extended to 46 for the box-directed flight. None of the **648** runs across both histories produced 903 followed by 1034 or 1038 in an update.

- **1481.** The last turns are 1212 → 1054 → 1019. On 3680 pushes from 1198 and 1199 leave Mario at (−1162.172, −2700.612, −6102.534). On 3681 forward speed reaches +306.954 among the nine sticks. All give X velocity below −133 and Z velocity below −265. The target is east and toward increasing Z. Alternatively tap Z on 3681 and center. Mario lands on rail **1169** on 3696 at Y −2589.284 with zero speed.
- **1541.** After turns on 1200 → 1193 → 1188 the drop is at (1446.498, −1944.401, −2734.756). All first sticks increase Z by over 273. In a separate replay choose the stick giving the largest signed speed on each poll, testing both axes −120 through +120 every 40 with raw radius ≥72. At 3702 Mario has +305.434 at Y −2364.401. By 3706 he crosses 306 at (−826.260, −2628.401, +2589.604) and by 3707 reaches +306.184. The extra speed comes far from the launch.
- **1502.** After 1192 at 3692 and 1038 at 3696, ten pushes on 1190/1191 lead to freefall at (1692.404, −2279.989, −6271.506). A centered B press on 3701 gives the desired westward and positive-Z velocity (−202.994, +166.593) after contact with 974 and 975. By then Mario has already moved **away** to (2003.004, −2279.989, −6541.320). The +262.601 speed becomes −16 on the next neutral poll in backward air knockback. Instead tap Z on 3701 and center. Mario lands on **1176** at (1692.404, −2169.822, −6271.506) on 3716 with zero speed. This demonstrates rail access. In the [1176 follow-up](rail1176.md), all 198 continuations leave the rails below 18. Other ways of [rebuilding speed](../near-charge/README.md) remain open.
- **1220.** After 1186 → 1048 → 890, Mario heads roughly toward the box from (1406.697, −1873.561, −2041.220). As a direct alternative to T11, all 81 stick plans per history encounter 756 or 763 on the outside of the finish room. The closest horizontal approach to the box center is 1409.000 units, at X −4976, Z 5769.400 on 3737.

## What was searched

The [static ground screen](target-falls.cpp) uses the [same eight batches](../bypass-1192/late-branches.md#scope-and-reproduction) of 102,720 rows, including overlap. Run ordinary deceleration through 3795 or the first drop, unsupported movement or starting speed magnitude below 240. There are 48,799 first drops. Of these, 429 have magnitude ≥306. The highest such drop is at Y −2699.590 and the closest is 2140.856 horizontally from the reference query (919, −5600.55).

Even allowing departures as low as Y −2447, 78 below the reference launch height, the fastest qualifying magnitude is 303.214. Among 5,426 such departures at magnitude ≥300, none has positive horizontal velocity projection toward the reference query at departure. This is a direction screen before airborne input. It says nothing universal about subsequent collisions, other camera timings or other movement actions. These finite observations are outside Rocq.

## Reproduction

Use the [guide variables](../../docs/guide.md) in PowerShell.

```powershell
& $python -B "$pss/instrumentation/fast-reset/target-falls.py" $movie
```

To repeat the optional screen with the eight start files and surface dump in Ubuntu-24.04 from the workspace root, run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/target-falls.cpp" -o build/pss-tyler/corner-study/target-falls
cd build/pss-tyler/corner-study
./target-falls ../air1044/starts ../angled-downhill/gen.starts ../angled-downhill/all.starts \
    ../charge-downhill/combined ../downhill/triple ../downhill/walk ../before1190/variants \
    ../late-branches/short > target-falls.log
```

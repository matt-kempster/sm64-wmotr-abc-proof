# Which of the 19 rebound regions can Mario enter from the ground?

**One has a demonstrated local entry.** In the JP replay Mario starts in a supplied uphill butt slide on 1597, crosses the inside edge and lands back on 1597 with the bounce spent. He hits the next bend six air updates later. We have neither a controller path to the starting slide nor a box-star pickup from this rebound.

The other **18 groups** fail the calculator's ordinary entry test. The search covers the full [wider regions](airlead.md) with their timing, speed and heading constraints. An exclusion here says nothing about getting onto the same floor at walking speed, or about other timings and actions.

## The two controller inputs

Kieran's fast44 opening supplies the game context. We supply one grounded state on 1597 at X 4868.5, Y −345.547089, Z 5743.5, speed +320.110046 and facing +27200. The incoming slide velocity is aligned with facing. The camera permits steering. Keep A held throughout. The sticks below are raw values for this replay's camera.

| Stick | Event | X | Y | Z | Speed | Facing |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| (42, 67) | Ground quarter 3, over 1652 | 4988.317 | −320.101 | 5540.470 | +318.510 | +27209 |
| (75, −38) | Air update 1, quarter 1, bounce on 1597 | 5031.963 | −294.479 | 5474.273 | +317.160 | +26697 |

The last support was 1597 at X 4948.378, Z 5608.146. One quarter later the only static floor under Mario is the death plane at Y −8191. That meets the game's greater-than-100 drop test. His first air quarter crosses back over the road while his feet are still about 25.62 units below it. The game can select that floor and snap him onto it. Gravity gives −4 before the bounce, so he leaves at +2 vertically with timer 1 and action state 1. There are no wall pushes during either input. This is a way to spend the first bounce quickly without needing a long fall.

The [JP replay](../instrumentation/fast-reset/leadforward_jp.py) and [calculator](../instrumentation/fast-reset/leadforward.cpp) agree on the takeoff, bounce and subsequent knockback. The raw sticks after the bounce are in the replay. If we ignore collisions, three full-stick directions at relative yaw 12032 followed by 29 at 12240 give the desired +292.614746 speed, −23728 facing and Y −1914.479248. That calculation has no X/Z guarantee. In the actual level, Mario scrapes 1342, 1344–1347, then encounters 1348 on update +6 and enters backward air knockback at +312.624939.

## Coverage

Here j is the first air movement on which Mario rebounds. The n subsequent full air movements end one update before the desired landing on 1541 or 1220. The earlier search fixes the destination at X [1588,1593], Z [−2696,−2694], Y [−1919.165771484375,−1904.8060302734375], speed +292.61474609375, facing −23728 through −23721, vertical speed −75, airborne butt slide with the first bounce spent.

| Rebound floor | Pairs (j, n) | Supported departure into the group |
| --- | --- | --- |
| 1597 | (1, 32) | JP example above |
| 1599 | (1, 32) | Excluded |
| 1601 | (1, 30), (1, 31), (2, 31) | All excluded |
| 1602 | (1, 30), (1, 31), (2, 31) | All excluded |
| 1606 | (1, 29), (1, 30), (2, 30), (3, 30) | All excluded |
| 1612 | (1, 30), (2, 30), (3, 30) | All excluded |
| 1614 | (3, 29), (4, 29) | Both excluded |
| 1615 | (4, 29) | Excluded |
| 1619 | (4, 29) | Excluded |

* [Entry calculation](../instrumentation/fast-reset/lead19.cpp). Reconstruct all 465,250 floor-query and timing combinations from the mesh and rounded vertical replay. Use each entire unit square, including the upper boundary for safety. The bounding cuboids can contain holes, and a position can appear under more than one timing. Cover the squares in 32-unit tiles. Reverse all four contact quarters, with a larger box for the unsnapped Y, optional wall corrections, the air turn and speed bounds and the intervening floor checks. Split uncertain intervals in speed, yaw and position. A prior support must be within one vertical unit, and the last ground displacement before pushes fits within 100 units per axis. A possible launch must have more than 100 units of clearance below it. The [per-group counts](../instrumentation/fast-reset/lead19.csv) in the rejection and open columns count leaves of the subdivision, not distinct positions.
* The first 15 exclusions grant arbitrary ground direction. For the three update-four groups we also use the length of the last ground displacement and the positive-speed rule in `update_sliding_angle`. Facing can differ from slide yaw by up to a quarter turn. We grant 64 additional yaw units for lookup rounding, 513 per air movement, and optional body pushes. Removing that direction requirement alone leaves unresolved boxes on 1619 at the coarser depth. The later flight check independently excludes all three update-four groups.
* [Onward flight](../instrumentation/fast-reset/leadprojection.cpp). Check forward progress along five directions against the backward position bounds. Charge for turning and speed together using extrema over all 4,096 trig-table entries at nine weights. Include the first five updates' floor tests. This eliminates six groups independently, retaining 479 of 757 heading bins across 13 groups. All 4,414 earlier supplied continuation schedules survive in their own position tiles and yaw bins. None demonstrates entry.
* A separate forward survey used 68,445 supported seeds and 22,449,960 ground trials. Its 23 matches all belong to 1597. The exclusions rely on the interval coverage above, independently of that sample survey.

These are necessary conditions for an ordinary positive-speed slide leaving genuine support, zero initial lift, static PSS geometry and uninterrupted air quarters. They grant extra freedom in the inputs. Remote slides, a different lift, canceled steps, new actions, different timer resets and different terminal states are outside the result.

## The remaining strip on 1597

The slanted inner edge has equation `D = 533 (X − 4860) + 331 (Z − 5748) = 0`. Every rebound cell has D ≥ 0. Across the remaining launch enclosure the support and drop checks give D ≤ 863, allowing for fractional positions. Any relevant wall pushes before the bounce can only decrease X and Z. The earlier flight and edge tests together leave facing +26160 to +27183 on the first air quarter, with stricter upper limits on later quarters.

The [next-quarter calculation](../instrumentation/fast-reset/lead1597.cpp) checks that the slide can stay airborne immediately after that bounce. This leaves **449 of 21,489** floor queries and 11,837 combinations of query and 16-unit heading bin. The [cell table](../instrumentation/fast-reset/lead1597.csv) lists necessary bounds with yaw unwrapped by subtracting 65536. Its quarter mask uses bits 1, 2, 4 and 8 for contact quarters 1 through 4. The combined limits are X [5016,5066), Z [5424,5502), Y approximately −299.1632 to −284.8147, speed about +313.9521 to +357.4904 and facing +26224 to +27167. These ranges contain holes. Only the supplied example has been checked here in JP.

## Why 1348 matters

[Supported1597.v](../proofs/Supported1597.v) checks the three static floor queries against every upward triangle on both generated meshes, the last ground quarter and the first air quarter with the observed velocity and no horizontal pushes, and the separate free-space velocity and vertical replay. It also derives yaw −9410 for 1348 and 1349 from the mesh and angle tables. Under the ordinary airborne turn bound, **every facing in the remaining range fails the wall angle test through update +8**, and the observed +26697 start fails through +9. The game must actually select one of those triangles for the angle test. A mere push does not suffice. The calculator's region coverage and the supplied initial state are outside Rocq.

From the observed rebound the calculator tried 2,359,296 schedules with two full-stick directions on a 128-unit grid and a switch after updates 1 through 9. Of these, 339,881 failed a necessary speed or heading test. The airborne continuation stopped on update +1 for 1,829,376 plans, +6 for 189,983 and +7 for 56. None survived ten updates with the required budget. This finite test leaves other schedules and starting states open.

**[Follow-up on all 449 cells](deep-1599.md#what-happens-at-the-1597-bend).** By air update +7, quarter 3, all paths compatible with the specified uninterrupted flight either land or encounter knockback. A deliberate landing and fresh launch can instead reach 1591 above +309. The new timing lies outside this exclusion.

## Reproduction

The selected audit passed with 173 of 173 modules in the main theorem's import closure, six allowed foundations for the main statement and four for the local 1597 result. Both calculator tables reproduced, and the JP replay matched all eight saved inputs.

Generate the wide and stick logs as in [airlead.md](airlead.md). From the PSS project in Ubuntu-24.04, with the existing static geometry, run

```sh
p=$PWD
for name in lead19 leadforward leadprojection lead1597; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "instrumentation/fast-reset/$name.cpp" -o "build/$name"
done
(
  cd ../../../build/pss-tyler/corner-study
  OMP_NUM_THREADS=5 "$p/build/lead19" "$p/build/airlead-wide.log" "$p/build/aircone-wide.log" 32 2048 > "$p/build/lead19.log"
  "$p/build/leadprojection" "$p/build/airlead-wide.log" "$p/build/aircone-wide.log" "$p/build/airsticks.log" > "$p/build/leadprojection.log"
  "$p/build/lead1597" "$p/build/lead19.log" "$p/build/leadprojection.log" > "$p/build/lead1597.csv"
  "$p/build/leadforward"
  "$p/build/leadforward" "$p/build/airlead-wide.log" "$p/build/aircone-wide.log" 8
)
python3 -B instrumentation/fast-reset/lead19_summary.py > build/lead19.csv
for name in lead19 lead1597; do
  diff --strip-trailing-cr "instrumentation/fast-reset/$name.csv" "build/$name.csv"
done
```

From the Windows workspace root run

```powershell
$base = 'reference-sm64-wmotr-abc-proof'
$src = "$base/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$py = "$base/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $py -B "$src/leadforward_jp.py"
```

From the PSS project in Ubuntu run

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Supported1597 supported_1597_checked
```

# Can an early freefall feed an airborne butt slide above +303?

The landing works on the slower floor 984 control. None of the faster departures tested reached a live landing. Every modeled positive drop above +303 already points away from the target on at least one axis. For these starts, try changing the **grounded departure** or finding a collision that moves Mario back toward the road.

## Calculator

`fall303.cpp` follows 402,571 archived starts with the static deceleration model through sample 3750. Each update starts at speed magnitude at least 286. Stop at the first drop or unsupported step. Across all drop heights there were 28,232 negative and 65,236 positive drop visits. Deduplicating positive drops by X, Y, Z, speed, facing and floor leaves 51,666 states including 8,728 above +303.

For those 8,728, the last recorded turn was 1019 (633), 1135 (6), 1140 (2,146), 1156 (1), 1187 (132) or 1188 (5,810). Consider the square extending 300 along each axis around X 993.000122, Z −5614.000488 near 1510. During fixed-facing freefall, `update_air_without_turn` gives horizontal components `v sin(yaw) + side cos(yaw)` and `v cos(yaw) − side sin(yaw)`. Assume forward speed v stays at least 140 and side stays within ±10. For X outside the square, take d = ±1 pointing away on X. Check whether `140 d sin(yaw) − 10 |cos(yaw)|` is positive. If so, every stick drives Mario away on X. Otherwise try the corresponding Z test with sine and cosine swapped.

All 8,728 passed, 633 heading away on −X and 8,095 on +Z. On the selected axis the initial gap exceeded 1,776.57 and the outward speed exceeded 34.62. All 51,666 in the broader set passed too, with gap over 983.23 and outward speed over 21.98. This calculator condition rules out a direct arrival inside this square by stick alone while those assumptions hold. It leaves open wall pushes, wind, changes of action, a slower phase, an intermediate landing and other departure states.

The additional `land-drop1191.cpp` descent model tested 14,929,842 flights. Choose neutral or one of 16 directions relative to facing for the first three updates, then choose again for the rest. Stop on first landing, knockback, unsupported step, Y below −4590 or after 49 updates. No landing on a floor other than 1652/1653. This is a static approximation with omissions including ceilings and ledges.

## JP controller replay

`fall303.py` uses Kieran’s opening with A inherited. The slower control, row 7380, lands from freefall on 984 at sample 3743. Neutral immediately launches a fresh butt slide at +225.541351 and yaw −12517. Opposite inputs on the next update give −13029 and −12005, both at +224.191345. This is a fresh slide after freefall, distinct from resetting an earlier airborne slide.

For the faster comparison, group the supported prefixes above +303 from eight archived sources by previous floor and last wall. Take each extremum of X, Y, Z, yaw and speed per group, removing duplicate row indices. All 35 controller replays matched the archived freefall, coordinates, floor, facing and speed. The same 17 × 17 schedules, with stick direction converted using the camera, produced the following results.

| Floor / wall | Starts | Backward air knockback | Still freefall at cutoff |
|---|---:|---:|---:|
| 1456 / 1140 | 6 | 0 | 1,734 |
| 1456 / 1156 | 1 | 0 | 289 |
| 1481 / 1019 | 8 | 2,312 | 0 |
| 1483 / 1019 | 5 | 1,445 | 0 |
| 1584 / 1187 | 9 | 1,749 | 852 |
| 1584 / 1188 | 6 | 1,164 | 570 |
| Total | 35 | 6,670 | 3,445 |

All 6,670 knockbacks gave −16 on the next neutral update. Separate centered first-airborne B and Z tests across the 35 starts produced dives at up to +46.65 and ground pounds at zero. These are bounded tests. Neither the full set of controller histories nor arbitrary action transitions have been excluded.

## Reproduction

Use the existing local route archives, including `highLipLand/screen.json`, and start from the workspace root. For the calculator use Ubuntu-24.04.

~~~bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -ffp-contract=off -O3 -fopenmp -Ireference-sm64-decomp/include "$p/instrumentation/fast-reset/fall303.cpp" -o "$p/build/fall303"
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=2 "../../../$p/build/fall303" 16
~~~

For JP use PowerShell.

~~~powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$p/instrumentation/fast-reset/fall303.py" build/pss-tyler/into1044/fast44.m64 16
~~~

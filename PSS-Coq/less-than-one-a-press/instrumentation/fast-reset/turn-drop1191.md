# Can Mario turn before the 1191 drop?

Yes, if he changes the wall approach early enough. On one controller line he leaves the road three updates earlier with 3.913 more speed. On another he rotates his facing by 6,811 yaw units (37.41°) compared with the old +19402. **Both still send Mario east.** For a westbound freefall we had to reflect *off* 1191 earlier, then lose contact with the road somewhere else.

## Seven JP controller replays

Kieran's opening through the ordinary PSS entrance, then pad inputs alone. Each line repeats with inherited A and separately with A up. The two histories agreed on the listed values. The last two turns are completed speed-sign reversals, counted separately from pushes on the drop update. The table gives Mario's actual velocity at the end of the update. When he travels backward, facing alone can be misleading.

| Prefix | Last two turns | Freefall sample | Signed speed | Facing | X velocity | Z velocity |
|---|---|---:|---:|---:|---:|---:|
| 103553 | 1015 → 1201 | 3699 | +288.171 | +19402 | +276.271 | −81.958 |
| 1456 | 1014 → 1200 | 3696 | +292.084 | +18918 | +283.547 | −70.101 |
| 4354 | 1014 → 1200 | 3702 | +285.226 | +18671 | +278.487 | −61.639 |
| 8963 | 1189 → 1037 | 3707 | +281.673 | +26213 | +165.703 | −227.776 |
| 2728 | 1188 → 1042 | 3712 | −269.086 | −4256 | +106.776 | −246.994 |
| 16526 | 1038 → 1191 | 3708 | −280.270 | +26792 | −152.117 | +235.397 |
| 18025 | 1037 → 1190 | 3715 | +273.346 | −12125 | −250.904 | +108.466 |

Row 1456 turns at 1128 → 1212 → 1054 → 1014 → 1200. After the last turn on 3685, five pushes on 1191 send Mario into freefall at (1685.642, −2282.411, −6269.221). He is within 1.67 XZ units of the old drop. The following centered update still contacts 974 and 975. Row 8963 takes alternating pushes on 1190 and 1191 and then reaches 974. Row 2728 misses 1191 on the drop update and contacts 1190 twice. His negative speed and negative facing still give positive X velocity.

On row 16526, 1191 reverses the speed on 3704. Four updates later Mario drops at (956.560, −2369.000, −5556.374) with pushes from 1037 and 1038. On row 18025, he follows 1190 → 1037 → 1190 and leaves the road at **(932.147, −2369.358, −5589.897)** with no wall pushes on that update. This is an observed airborne position over floor 1653. It is 14.234 XZ units from the [successful comparison drop](front1191.md) at (921.320251, −5599.138184), or 16.580 from the older (919, −5600) marker used for the [17.054 pass](west1509.md). Neither point defines the entire overlap. No replay above has the ordered 903 → 1034/1038 contact that nim's T11 needs.

What about pressing Z on the closest pass? With both A histories, a centered Z tap on 3716 lands on 1033 at 3731 with speed zero. Delay Z by one update and the area exits on 3805. Center throughout and it exits on 3797. None produced the pair or the box star.

## How much can a technique change?

I tested the [30 movement alternatives](controller_transitions.py) on each line and each A history. These include the neutral threshold, C-up timing, braking with B, kicks, slide inputs and rollout. A sequence takes the place of the recorded polls starting at the tested sample, then the original controls resume. The counts include different schedules with the same outcome.

* **Before the lock.** At C-up minus one, C-up itself and the next poll, 840 of 1,260 branches changed yaw by the original drop sample. Twelve were in freefall at that sample with a different yaw. For example, in row 16526 delaying C-up on 3626 gives −280.170 and yaw −22234 at 3708, but Mario is at X 2284.003, Z −2760.085. Among all airborne observations with speed magnitude at least 250 after a yaw change through the original drop sample, the closest was still 3,006.562 units from the paired comparison drop.
* **At the final approach.** Start on any of the 16 polls ending on the freefall update, including that update. Through the drop, 6,622 of 6,720 branches changed the tuple of camera request, first-person input and neutral input at some point. Zero changed action, yaw, position, velocity, speed, floor or ordered wall pushes. These are truncated comparisons through the instant of departure. Steering after the drop is a separate test.

## Where did the seven come from?

The [geometric screen](turn-drop1191.cpp) reuses the three [west1509](west1509.md) and three [sweep1184](sweep1184.md) banks. The projected final walking headings come from the available stick directions and each prefix's camera and facing. Continue in ordinary first-person deceleration while starting each update with speed magnitude at least 255, through 3750 at the latest. Stop on the first drop, unsupported geometry or loss of the floor. This is a model of particular input families. It neither simulates arbitrary actions nor proves a lower limit on reached headings.

Of 15,254,833 rows, 5,042,046 had a first modeled drop within those limits. Restricting to 0 ≤ X ≤ 3000 and −7200 ≤ Z ≤ −4000 kept 4,028 rows. The counts include duplicates. There were two groups.

| Floor at start of drop quarter | Rows | First airborne X | First airborne Z | X velocity |
|---|---:|---:|---:|---:|
| 1502 or 1507 | 2,081 | 1683.001 to 1877.282 | −6421.647 to −6267.001 | +106.776 to +283.547 |
| 1510 or 1511 | 1,947 | 931.186 to 980.787 | −5589.969 to −5550.225 | −251.639 to −92.590 |

All 1,755 rows with a radius-50 push by 1191 during the drop update were in the first group. The second group's closest airborne position to the old row 103553 drop was still 1,006.588 XZ units away. The ranges use the direction of signed speed in the game's 16-unit trig bins. Only the seven named lines above were replayed here. A westbound launch from the first group remains open outside this search.

## Reproduction

The [JP script](turn-drop1191.py) includes the selected pad rows. Run from the workspace in PowerShell with the local movie and Wafel Python.

```powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $py -B "$f/turn-drop1191.py" $movie --early --menu
```

For the independent search, use the existing six banks from [west1509](west1509.md#reproduction) and [sweep1184](sweep1184.md), angle list and JP surface tables. In Ubuntu-24.04 from the workspace root run

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/turn-drop1191
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/turn-drop1191.cpp" -o build/pss-tyler/turn-drop1191/screen
(cd build/pss-tyler/corner-study && OMP_NUM_THREADS=3 ../turn-drop1191/screen > ../turn-drop1191/drops)
python3 "$src/turn-drop1191.py" --summary build/pss-tyler/turn-drop1191/drops
```

The space-separated columns are bank, prefix, final stick code or archive ID, sample, X, Y, Z, signed speed, facing, destination floor, floor before the drop quarter, last turn, preceding turn, quarter, and flags for radius-50 pushes by 1191 and 1190 during the four movement quarters. Bank order is archive, bend, rear, sweep, mirror, tune.

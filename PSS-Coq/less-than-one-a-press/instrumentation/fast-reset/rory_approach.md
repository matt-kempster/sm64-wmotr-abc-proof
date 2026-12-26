# Can Mario turn back to Rory’s rail on his first freefall?

**The closest fast example is already heading away.** On the floor 982 route through walls 1009, 1200, 1193 and 1188, Mario goes airborne at sample 3686. He is only 78.280 horizontal units from Rory Coughlan’s landing at (1480, −2786.16), with +304.311 speed and enough height. The very best of the 65,536 possible raw stick pairs on 3687, with A inherited and no other buttons, **increases** that distance by 301.408 units. B with a centered stick produces a +46.65 dive. Z starts a ground pound at zero forward speed.

The downhill example at 3711 already moves toward more negative Z, but Mario is east of the rail and still moving east. Even with the wall corrections on the next update, every stick pair increases the distance. The best one adds 199.262 units. An earlier turn or a collision that changes direction is still worth testing.

## Exact controller checks in JP Wafel

Start with Kieran’s opening as in the other 982 tests. Use the indicated template from `turn_before_drop.py` starting at sample 3585. Stick edits in the first column have no new buttons. On the listed C-up sample use that button with the given stick, then (0, −120) without C-up for one sample, then center. Keep A held from entry or run a separate A-up history throughout.

| Template and stick edits | C-up | First freefall | X, Y, Z | Speed, facing | X, Z velocity |
| --- | --- | --- | --- | --- | --- |
| via1136, 3610 (−66, 24) | 3611 (−22, −128) | 3686 | 1446.392, −1942.506, −2715.462 | +304.311, −4196 | −119.467, +279.880 |
| fast44, 3624 (37, 102), 3625 (−104, −80) | 3626 (−79, −124) | 3711 | 2325.824, −1940.011, −2760.491 | +277.884, +24401 | +199.781, −193.150 |
| fast44 unchanged | 3626 (−38, −124) | 3705 | 2303.069, −1858.395, −1881.300 | −283.884, −27181 | +144.823, +244.164 |

All ten starts in `rory_approach.py` matched the projected drop on position, signed speed, facing and lower floor to within 0.001. The two histories gave identical values there. Under neutral input the camera request and first-person flags clear one update after the drop. That permits limited sideways acceleration in ordinary freefall.

For **each** A history, the first air update was checked with 65 sticks and six button combinations per start. No extra buttons and C-up each gave 650 freefalls. B and B with C-up each gave 650 dives. Z and Z with C-up each gave 650 ground pounds. None of the 3,900 outcomes ended closer to Rory’s landing point. There were 282 outcomes with wall pushes. A further 2,100 trials per history used 30 short movement alternatives at seven times per route, the last aimed walk, the following update and five samples centered on the drop. From the sample after the original drop through 20 updates after that drop, no trial reported a freefall landing on 1541. The two exhaustive stick checks above were run with inherited A only, with best sticks (−128, −96) and (45, −82), respectively.

## A limited exclusion for straight freefall

The calculator screened 133,342 archived starts and 1,248,369 modeled last walks using the same flat-road rules as `rory_access.cpp`. It followed uninterrupted deceleration through sample 3795 while the preceding speed magnitude was at least 240. The first drop occurred in 359,797 rows. Another 849,440 stopped on unsupported geometry and 172,474 ended at the time or speed cutoff. These counts include duplicates and calculator predictions. The ten controller replays above are the independent checks.

* 291,196 drops were at or above Y −1942.605347. The 10,888 among them at speed magnitude ≥300 had just two facing values, −4196 (9,516) and +7978 (1,372). Both point uphill in those rows.
* Expand the target to X 1456–1520, Z −2811 to −2750 and admit drop heights down to −2024, allowing extra space below Y −1945 for the floor query. All 351,761 retained rows have at least one separating direction. Mario is west of the rectangle and moving west, east and moving east, or above its Z range and moving toward larger Z. Along at least one such axis the outward velocity component is greater than 0.398 times speed magnitude in every row.
* For plain freefall with fixed facing, zero initial vertical velocity, no wind and no position corrections, `update_air_without_turn` can reduce speed magnitude by at most 0.35 + 1.5 + 2 per update. Sideways speed is at most 10. Round these limits up to 4 and 11. The smallest initial magnitude exceeds 239. Through 32 updates the sign cannot change and the outward component stays above 0.398 × (239 − 4 × 32) − 11 = 33.178 units per update. Each uncorrected quarter moves farther outside. Ordinary gravity at −4 per update capped at −75 drops Mario 1,659 units by then, from an initial Y below −556.

This argument starts **after** the first drop and ends at the first correction, action change or landing. It says nothing about a different ground departure, a wall push in any quarter, a later landing, or the viability of Rory’s spot in general. It is a finite screen and a conditional calculation, without a Rocq theorem.

## Reproduce locally

Use the existing `bend1200`, `fixed-r`, `drop-direction`, `joint3603` and `corner-study` datasets. From the workspace in Ubuntu-24.04 run

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/rory-approach
g++ -O3 -std=c++17 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include "$src/rory_approach.cpp" -o build/pss-tyler/rory-approach/scan
(cd build/pss-tyler/corner-study && OMP_NUM_THREADS=3 ../rory-approach/scan > ../rory-approach/drops)
```

From the same workspace in PowerShell use the project’s JP Wafel Python runtime.

```powershell
$src = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
& reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe -B "$src/rory_approach.py" build/pss-tyler/into1044/fast44.m64 --survey build/pss-tyler/rory-approach/drops --all-sticks
```

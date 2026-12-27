# Can a downhill turn on the east side feed Rory’s landing?

**Walls 1701 and 1663 solve only half the problem.** Both can send Mario downhill after a turn on 1191. On all 17 selected controller runs he was still going east, away from the road. [Rocq](../../proofs/PinReturn.v) gives a reason to change the wall order before trying more sticks on that flight. On the other side of the road, an [earlier B release](pinBypass.md) actually passes Rory Coughlan’s rail in the air at low speed. These are separate runs. The [fast downhill landing that leads to the box star](../../docs/rory-pin.md) still starts in a supplied state.

## Controller evidence

Start with Kieran’s opening, the ordinary PSS window warp after the castle preparation and the floor 982 charge. The [saved inputs](pinReturn.pads) start on 3585. In JP, all 22 selected prefixes reproduced the projected freefall, position, speed, facing and new floor to within 0.001. A held from entry and A up throughout gave the same measurements. The script checks that no new A press occurs.

On the fastest of the nine 1701 drops, wall 1191 turns Mario on 3704 at X 1546.875 and Z −6297.658. He climbs to 1230, turns on 1701 on 3728 and leaves the road one update later. The eight 1663 drops start farther down. Here are two examples, with positions rounded for display.

| Last turn | First freefall | X | Y | Z | Speed | Facing |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1701 | 3729 | 2283.218 | −1479.995 | −83.129 | +258.226 | +31568 |
| 1663 | 3745 | 2283.498 | −1841.134 | −1828.882 | −243.084 | −1456 |

We tried 30 movement sequences starting four, two and one updates before the drop and one after. From the first freefall we also tried center and 32 directions aimed relative to Mario each poll. That makes 2,601 trials per A history. During the next 40 updates or until leaving the course, 297 trials per history had at least one wall push. None reported a freefall landing, airborne butt slide, box break or pickup. The closest horizontal pass on a sampled update at Y ≥ −2024 came from 1663. Aiming −16384 relative to facing put Mario at X 2375.905, Z −2774.040 on 3749, **895.987 units** from (1480, −2786.16).

The five comparison drops got the 30 movement sequences, 32 directions and center from the first freefall. The 315 trials per history included 92 with pushes and no such landing, airborne slide, box or star event. These counts include equivalent controls and do not screen all mid-update contacts.

## What the movement rules exclude

Use a generous rectangle around the demonstrated landing, X 1456–1520 and Z −2811 to −2750. The limits below concern entering that rectangle. There is no claim that every possible pickup has to use it.

* **Any facing on the direct eastern return.** The generated JP and US triangles for 1701 and 1663 have normal yaw 32768. An ordinary turning hit negates the incoming facing modulo a full turn and changes the speed sign. The horizontal sine also changes sign, allowing zero at lookup boundaries. Rocq checks all 4096 direction bins in both versions. If the forward motion was east, this reflection alone cannot send it west.
* **Where the 353 units come from.** Start at X ≤ 1733 near 1191. Reach freefall at X ≥ 2225 by an incoming straight leg with nonnegative travel scale and less than 492 extra eastward units, including any displacement through the first drop. This forces an eastward incoming component. Keep the reflected forward coefficient or a larger eastward one. From magnitude 234–305 the ordinary fall allows at most 2.75 units of travel west per moving quarter before corrections. Even 128 such quarters account for only 352 of the required 705. Reaching X ≤ 1520 therefore needs **at least 353 extra westward units**. The coordinates and displacement limits are explicit hypotheses. The theorem does not infer them merely from wall IDs.
* **The 17 actual drops are worse.** From X ≥ 2282 and magnitude 243–305, their outward sine coefficients are at least 29/256 after accounting for speed sign. Returning in n moving quarters requires at least **762 + n/2** units of net correction toward the road.
* **The faster uphill drops.** From Z > −2750 with magnitude 295–305 and outward Z coefficient ≥23/32, reaching Z ≤ −2750 requires **more than 27n** extra downhill units. This covers the four fast signed headings below. The +304.384 example already starts at Z −2714.168.

The proof uses CompCert binary32 for drag, acceleration, direction components and quarter movement. It allows normalized forward stick projection in [−1,1] and lateral speed up to 10 on either side. It covers up to 32 ordinary air updates without wind, in-range starting coordinates on each counted quarter, and either speed sign. Corrections include pushes and other displacement beyond those movements. A stopped quarter can be omitted if it adds no displacement. The proof allows separate valid speed prefixes for each quarter. It does not reconstruct the game loop or verify the input enumeration. A different turning wall, a new action or enough extra displacement needs a separate check.

## How we chose these histories

The [calculator](pinReturn.cpp) followed 15,254,833 archived and projected starts from [six banks](turn-drop1191.md) through uninterrupted deceleration. It stopped at the first drop, unsupported update, sample 3795 or preceding speed magnitude below 235. There were 4,563,912 first drops at Y ≥ −2024. For each, take the largest outward component of the unit travel direction among axes that are already outside the rectangle. The minimum was 0.114795. Only 17 rows had a value at most 0.15. All 17 were replayed.

The maximum drop magnitude was 304.383942. There were 1,539,580 first drops at magnitude ≥295.79 and Y ≥ −2024. All were above the rectangle in Z, with minimum Z −2742.029. The table gives the number of projected rows, including duplicates, and the fastest replay in each group.

| Facing | Projected rows | Signed speed | Last turn |
| ---: | ---: | ---: | ---: |
| −4196 | 831,521 | +304.383942 | 1188 |
| +7978 | 383,861 | +302.783966 | 1048 |
| +24790 | 285,368 | −299.042999 | 890 |
| +29392 | 38,830 | −296.537506 | 1189 |

The fifth comparison minimizes the outward component at magnitude ≥270. Among the measured grounded endpoints on 1220 or 1541, none pointed both downhill and west. The search inspected final headings after each complete ground update, so it cannot decide what happens after a different action or a mid-update departure. Study an earlier westward turn or a different way into the fast slide on the road side.

## Reproduce

From the workspace root run the [JP script](pinReturn.py) with the project Wafel Python and argument `build/pss-tyler/into1044/fast44.m64`. The saved file contains the input triples following the vertical bar. Earlier columns identify the expected comparison and are never written into the game. To regenerate it, compile `pinReturn.cpp` as in [the six-bank survey](turn-drop1191.md) with C++17, `-O3 -ffp-contract=off -fopenmp` and the decomp include directory. Run the program from `build/pss-tyler/corner-study` and save standard output as `../pinReturn/verified`. From the workspace root run `pinReturn.py select verified` with the same Python.

The PSS audit checked `PSS.Proofs.MainTheorem pss_speed_boundary` and `PSS.Proofs.PinReturn pin_return_checked` with the full build on Coq 8.16.1 and CompCert 3.15. All 87 modules were connected. The audit checks integration and allowed assumptions. It leaves the controller route open.

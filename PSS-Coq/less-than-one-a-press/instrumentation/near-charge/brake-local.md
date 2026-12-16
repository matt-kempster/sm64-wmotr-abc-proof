# C-up braking into nim’s T11 from floor 1507

**Two supplied braking starts on floor 1507 lead to the box’s own star with A inherited.** The lower entry speed is **+304.305908**. Four centered updates raise it to +306.045929 as Mario leaves the floor through T11. With A up, the same two preparations and respective inputs land on 1033 but miss the box. The [approach tests](approach.md) find a westward controller arrival and a drop blocking the straight grounded approach to each supplied point. Reaching a working braking start by controller input remains open.

nim identified T11. Kieran made the reference recordings. These are prepared JP Wafel replays and a finite static search outside Rocq. The distinction between the entry and launch speeds matters. The [direct launch bound](../../docs/t11-facing.md) concerns speed **after** the last ground acceleration. Both braking cases launch one binary32 step above the +306.045898 example.

## Prepared pickups

[brake-local.py](brake-local.py) enters the slide with A already held or up throughout. It performs the first 160 controller polls of [braking-inputs.csv](../../braking-speed/braking-inputs.csv) with that A state, checking for no new A press. Before any placement, Mario is in `ACT_BRAKING` at (2316.799805, 5969.333984, −5169) with speed +48.060379, yaw −11087, camera mode 9 and `gCameraMovementFlags = 0x2000`.

For each trial, supply position, cached floor 1507, floor height equal to Y, signed forward speed and facing yaw −14480 **once**. The script checks each Y against the JP plane with the integer X/Z query and rounded single-precision arithmetic. The action and camera come from the controller prefix. No subsequent edits are made to game state.

| Start | X | Y | Z | Signed speed | Centered polls to pair |
| --- | ---: | ---: | ---: | ---: | ---: |
| Farther east | 1880.67236328125 | −2256.505859375 | −5777.86328125 | +304.305908203125 | 4 |
| Nearer | 1807.56884765625 | −2267.972412109375 | −5764.3681640625 | +304.4825439453125 | 3 |

The farther start gains speed through +304.715973, +304.934326 and +305.487579. The third update ends at **(993.000061, −2369.000244, −5614.000488)** on the approach to the overlap. The nearer start passes +304.892609 and +305.492676. Neither line touches a wall on its lead updates. Both enter freefall at +306.045928955078125 on consecutive same-point pushes from 903 and 1034 and reach (919.066589, −2369.000244, −5597.623047).

Each line has its own fixed 66-stick continuation. The landing is on 1033 two polls after the pair. A practical difference from the [decelerating finish](../contact-306/README.md) is the stored slide yaw. Braking leaves it at −14480, while the earlier decelerating preparation left +32483. Matching the earlier intended yaw on the third poll produced the wrong sliding direction even after matching landing position and speed. The new inputs compensate for that slide yaw difference as well as the camera.

This short preparation crosses the finish timer early. After the first 50 steering polls, time stops and Mario stays in place for **114 centered polls**. The remaining stick inputs resume, with Z on steering polls 60 and 61, followed by centered input. Relative to the T11 pair and counting those 114 polls, the inherited-A trials both break the box at **176**, see its star at **185**, and use that star at **264** in action `0x1904`. The verifier checks the star’s parent against the box and Mario’s used object against that same child. A longer arrival may have a different camera or timer state and need a different continuation.

## Local acceleration screen

[brake-local.cpp](brake-local.cpp) models an already active brake. On ordinary slide slopes, signed speed approaches zero by 0.4 then adds or subtracts 5.3 times the horizontal normal magnitude according to facing. Even oblique downhill facings can accelerate. Movement uses four quarters with the current grade and lower and upper wall queries. A glancing fourth-quarter wall allows braking to continue. A bonk, drop, missing floor or departure from the search region ends the sample. The screen omits ceilings, objects, camera transitions and action-entry checks.

The search uses a 2,400-unit X/Z radius about (993, −5614), ordinary floor IDs 683–1650 with minimum vertex Y below 5, excluding 868. For sloping faces, sample the triangular grid of barycentric weights in eighths. Require the same floor before and after the starting wall queries. Try every 256 yaw units and offsets every 16 from −256 through +256 about both contour directions. Test up to 240 updates. The 91 starting floors give **858,868 sampled starts per signed entry speed**, 8,588,680 total including repeated positions.

| Starting magnitude | Highest supported magnitude sampled | Initial floor of that example | Updates | Starts above 309 for 3+ consecutive updates, positive / negative |
| ---: | ---: | ---: | ---: | ---: |
| 35 | 107.308296 | 1483 | 108 | 0 / 0 |
| 131 | 153.088470 | 1484 | 33 | 0 / 0 |
| 300 | 307.810394 | 1501 | 10 | 0 / 0 |
| 305 | 312.806732 | 1507 | 11 | 7,313 / 7,313 |
| 309 | 316.831116 | 1507 | 11 | 71,977 / 72,024 |

JP Wafel reproduced all five examples with either speed sign and both states of A. The ±305 example spends its last six tested updates above 309 in magnitude and ends at X −1342.239, Z −5252.084. The ±309 example spends all eleven above 309 and ends at X −1386.377, Z −5343.297. Those fast branches have already passed T11. The two successful finishes above use a different heading and position. None of these results supplies a low-speed entry into a repeatable local charge, a global maximum, or a controller connection into this braking action.

## Reproduction

With the existing JP Wafel runtime, from the workspace root in PowerShell run

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/near-charge/brake-local.py
```

For the static search use the [local surface dump](../late-1042/search/README.md) and run from the workspace root in Ubuntu-24.04.

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/near-charge
work=build/pss-tyler/corner-study
mkdir -p build/pss-tyler/late-west
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/brake-local.cpp" -o build/pss-tyler/late-west/brake-local
(cd "$work" && ../late-west/brake-local)
```

Rows list entry speed, trial count, number exceeding 309 in magnitude, number sustaining that for at least three updates, longest run, peak magnitude, peak after at least three updates, peak update, then the initial and peak X/Y/Z, signed speed, yaw and floor.

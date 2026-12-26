# How the two corner experiments led to the arch replay

These are the exploratory programs behind the [arch replay](../rory-arch.md) and the [Rory report](../../../docs/rory-pin.md). The controller replays in the parent directory are the evidence for the playable routes. Kieran supplied the opening. Rory Coughlan demonstrated the original guardrail pin.

## At the original pin

The lower grid starts Mario already braking at (1479.999146, −1942.605347, −2786.164551). It tries one facing per sine-table bin from −32768 through −16400 and positive speeds from 16 through 315 in steps of 0.1. The smallest tested speed to reach +315.1 in the corner band was +281.9 at yaw −24544. The start, action and facing are supplied. This is a finite search for a braking hold. It gives neither a global speed minimum nor a pickup.

In the JP comparison, a supplied +46.900002 with that facing stayed in braking through update 1867 at +282.513031. Update 1868 reads +282.639221 **after Mario has fallen off**. The last two columns of the lower grid give the highest terminal reading among the starts at or below 135 and the start giving that reading. Check the action before calling that speed usable. The JP comparison stops as soon as speed exceeds 315, so its +281.9 case stops at +315.088013 and the +315.1 test belongs to the calculator.

## At the upper arch

The second grid compares two idealized starting points at X 1480, varying angle around the diagonal. At the arch, a starting angle in the −24576 bin gave a much longer hold. The walking search then found the controller inputs recorded in [rory_arch.py](../rory_arch.py). It turns on the flat road and starts braking on 515.

The launch survey samples 65 B sticks per selected poll. It found 998 airborne results, or 996 rows after dropping equal motion states within each poll. The flight calculator uses ideal relative angles and static collision geometry. It skips launch speeds below 150 and omits the camera, ceiling handling and the rest of the action logic. Only the [JP replay](../rory_arch_flight.py) checks the actual raw stick choices on both flights. The three exhaustive B-only polls use a [separate test](../rory_arch_sticks.py).

## Reproduce the archived screens

Use the workspace JP Wafel Python with `-B` and [reproduce.py](reproduce.py). Pass the local `build/pss-tyler/into1044/fast44.m64` opening followed by one option.

* `--supplied` checks the eight starting speeds at the same prepared position.
* `--walk` finds the first matching arch approach through poll 541 using controls after the ordinary warp.
* `--launches <new file>` regenerates the flight survey input and refuses to overwrite an existing file.

Build each of [corners.cpp](corners.cpp) and [flight.cpp](flight.cpp) in Ubuntu-24.04 with the project’s C++17 settings, `-O3 -ffp-contract=off -fopenmp` and the local decomp include directory. Use the existing `build/pss-tyler/corner-study` directory containing the JP surface table as the working directory. The corner modes are `low` and `arch`. The flight calculator expects the launch rows at `../rory890/arch-launches`. Use three OpenMP threads for the archived configuration. Candidate output order can vary with scheduling.
